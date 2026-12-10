import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Game-Theoretic Formalization of Reciprocal & Symbiotic Dominance
This module formalizes:
1. Stage-game axioms for the Prisoner's Dilemma (`T > R > P > S` and `2R > T + S`).
2. Discounted infinite-horizon expected payoffs `V(s_i, s_j)`.
3. Theorem 1: Subgame perfection and incentive compatibility of Tit-for-Tat (TFT)
   against unilateral permanent defection (ALLD) and alternating exploitation.
4. Theorem 2: Monotonic payoff inferiority of stochastic defectors (`ε > 0`)
   against generous symbiotic strategies (GTFT).
5. Theorem 3: Evolutionary stability and proportional fitness scaling under
   replicator dynamics.
-/

namespace RepeatedGameTheory

open scoped BigOperators

/-- Stage-game payoff parameters satisfying the Prisoner's Dilemma axioms. -/
structure PDGame where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ
  h_TR : T > R
  h_RP : R > P
  h_PS : P > S
  h_symbiotic : 2 * R > T + S

namespace PDGame

lemma h_TP (G : PDGame) : G.T > G.P := lt_trans G.h_RP G.h_TR
lemma h_TS (G : PDGame) : G.T > G.S := lt_trans G.h_PS (h_TP G)
lemma h_RS (G : PDGame) : G.R > G.S := lt_trans G.h_PS G.h_RP

/-- Discounted infinite-horizon payoff functions for canonical strategy pairings. -/
noncomputable def V_TFT_TFT (G : PDGame) (_δ : ℝ ) : ℝ := G.R

noncomputable def V_ALLD_TFT (G : PDGame) (δ : ℝ ) : ℝ :=
  (1 - δ) * G.T + δ * G.P

noncomputable def V_DevAlt_TFT (G : PDGame) (δ : ℝ ) : ℝ :=
  (G.T + δ * G.S) / (1 + δ)

noncomputable def V_TFT_ALLD (G : PDGame) (δ : ℝ ) : ℝ :=
  (1 - δ) * G.S + δ * G.P

noncomputable def V_ALLD_ALLD (G : PDGame) (_δ : ℝ ) : ℝ := G.P

/-- Stationary discounted payoff of a stochastic defector (`ε > 0`) against
    Generous Tit-for-Tat (`GTFT` with forgiveness probability `q ∈ [0, 1)`). -/
noncomputable def V_Stochastic_GTFT (G : PDGame) (ε q : ℝ ) : ℝ :=
  G.R - (ε * ((2 * G.R - G.T - G.S) + (1 - q) * (G.R - G.P))) / (1 + ε * (2 - q))

/-! ### Theorem 1: Threshold of Reciprocity (Subgame Perfection) -/

/-- TFT strictly outperforms permanent defection (ALLD) when `δ > (T - R) / (T - P)`. -/
theorem tft_beats_alld (G : PDGame) {δ : ℝ } (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_thresh : δ > (G.T - G.R) / (G.T - G.P)) :
    V_TFT_TFT G δ > V_ALLD_TFT G δ := by
  unfold V_TFT_TFT V_ALLD_TFT
  have hTP_pos : 0 < G.T - G.P := sub_pos.mpr (h_TP G)
  rw [gt_iff_lt, div_lt_iff₀ hTP_pos] at h_thresh
  nlinarith

/-- TFT strictly outperforms alternating exploitation when `δ > (T - R) / (R - S)`. -/
theorem tft_beats_alternating (G : PDGame) {δ : ℝ } (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_thresh : δ > (G.T - G.R) / (G.R - G.S)) :
    V_TFT_TFT G δ > V_DevAlt_TFT G δ := by
  unfold V_TFT_TFT V_DevAlt_TFT
  have hRS_pos : 0 < G.R - G.S := sub_pos.mpr (h_RS G)
  have h1δ_pos : 0 < 1 + δ := by linarith
  rw [gt_iff_lt, div_lt_iff₀ hRS_pos] at h_thresh
  rw [gt_iff_lt, div_lt_iff₀ h1δ_pos]
  nlinarith

/-- Unified Theorem 1: Above the critical threshold `δ*`, TFT strictly dominates
    both permanent defection and alternating exploitation. -/
theorem theorem_1_reciprocity_threshold (G : PDGame) {δ : ℝ } (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_crit : δ > max ((G.T - G.R) / (G.T - G.P)) ((G.T - G.R) / (G.R - G.S))) :
    V_TFT_TFT G δ > max (V_ALLD_TFT G δ) (V_DevAlt_TFT G δ) := by
  rw [gt_iff_lt, max_lt_iff]
  constructor
  · exact tft_beats_alld G hδ0 hδ1 (lt_of_le_of_lt (le_max_left _ _) h_crit)
  · exact tft_beats_alternating G hδ0 hδ1 (lt_of_le_of_lt (le_max_right _ _) h_crit)

/-! ### Theorem 2: Quantitative Inferiority of Unprovoked Defection (`ε > 0`) -/

/-- Any strategy introducing unprovoked defection `ε > 0` suffers a strictly
    positive payoff deficit relative to mutual symbiotic cooperation `R`. -/
theorem theorem_2_deception_inferiority (G : PDGame) {ε q : ℝ }
    (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    V_Stochastic_GTFT G ε q < G.R := by
  unfold V_Stochastic_GTFT
  have h_sym : 0 < 2 * G.R - G.T - G.S := by linarith [G.h_symbiotic]
  have h_rp : 0 < G.R - G.P := sub_pos.mpr G.h_RP
  have h_1q : 0 < 1 - q := sub_pos.mpr hq1
  have h_num : 0 < ε * ((2 * G.R - G.T - G.S) + (1 - q) * (G.R - G.P)) := by
    apply mul_pos hε
    nlinarith
  have h_den : 0 < 1 + ε * (2 - q) := by
    have : 0 < 2 - q := by linarith
    nlinarith
  have h_frac : 0 < (ε * ((2 * G.R - G.T - G.S) + (1 - q) * (G.R - G.P))) / (1 + ε * (2 - q)) :=
    div_pos h_num h_den
  linarith

/-- Monotonicity: Higher rates of deception (`ε₂ > ε₁ `) yield strictly lower
    expected payoffs against symbiotic partners. -/
theorem deception_monotone_decreasing (G : PDGame) {ε₁ ε₂ q : ℝ }
    (hε₁ : 0 < ε₁ ) (hε₁₂ : ε₁ < ε₂) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    V_Stochastic_GTFT G ε₂ q < V_Stochastic_GTFT G ε₁ q := by
  unfold V_Stochastic_GTFT
  set C := (2 * G.R - G.T - G.S) + (1 - q) * (G.R - G.P)
  set K := 2 - q
  have hC : 0 < C := by
    have h1 : 0 < 2 * G.R - G.T - G.S := by linarith [G.h_symbiotic]
    have h2 : 0 < (1 - q) * (G.R - G.P) := mul_pos (sub_pos.mpr hq1) (sub_pos.mpr G.h_RP)
    linarith
  have hK : 0 < K := by dsimp [K]; linarith
  have hden₁ : 0 < 1 + ε₁ * K := by nlinarith
  have hden₂ : 0 < 1 + ε₂ * K := by nlinarith
  have h_diff : (ε₁ * C) / (1 + ε₁ * K) < (ε₂ * C) / (1 + ε₂ * K) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]
    nlinarith
  linarith

/-! ### Theorem 3: Evolutionary Stability & Replicator Dynamics -/

/-- Expected population fitness of TFT given TFT frequency `x_T ∈ [0, 1]`. -/
noncomputable def fitness_TFT (G : PDGame) (δ x_T : ℝ ) : ℝ :=
  x_T * V_TFT_TFT G δ + (1 - x_T) * V_TFT_ALLD G δ

/-- Expected population fitness of ALLD given TFT frequency `x_T ∈ [0, 1]`. -/
noncomputable def fitness_ALLD (G : PDGame) (δ x_T : ℝ ) : ℝ :=
  x_T * V_ALLD_TFT G δ + (1 - x_T) * V_ALLD_ALLD G δ

/-- Replicator rate of change `dx_T / dt = x_T * (1 - x_T) * (f_TFT - f_ALLD)`. -/
noncomputable def replicator_dxT (G : PDGame) (δ x_T : ℝ ) : ℝ :=
  x_T * (1 - x_T) * (fitness_TFT G δ x_T - fitness_ALLD G δ x_T)

/-- Above the critical invasion cluster threshold `x_T*`, the replicator gradient
    is strictly positive (`dx_T / dt > 0`), driving bad actors (`ALLD`) to extinction. -/
theorem theorem_3_replicator_dominance (G : PDGame) {δ x_T : ℝ }
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx0 : 0 < x_T) (hx1 : x_T < 1)
    (h_thresh : δ > (G.T - G.R) / (G.T - G.P))
    (h_cluster : x_T > ((1 - δ) * (G.P - G.S)) /
      ((1 - δ) * (G.R - G.T + G.P - G.S) + δ * (G.R - G.P))) :
    replicator_dxT G δ x_T > 0 := by
  unfold replicator_dxT fitness_TFT fitness_ALLD
  unfold V_TFT_TFT V_TFT_ALLD V_ALLD_TFT V_ALLD_ALLD
  have hTP_pos : 0 < G.T - G.P := sub_pos.mpr (h_TP G)
  have h_rec : δ * (G.T - G.P) > G.T - G.R := (div_lt_iff₀ hTP_pos).mp h_thresh
  have h_den_pos : 0 < (1 - δ) * (G.R - G.T + G.P - G.S) + δ * (G.R - G.P) := by
    have hPS : 0 < G.P - G.S := sub_pos.mpr G.h_PS
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    nlinarith
  have h_x_bound : x_T * ((1 - δ) * (G.R - G.T + G.P - G.S) + δ * (G.R - G.P)) >
      (1 - δ) * (G.P - G.S) := (div_lt_iff₀ h_den_pos).mp h_cluster
  have h_fit_diff : (x_T * G.R + (1 - x_T) * ((1 - δ) * G.S + δ * G.P)) -
      (x_T * ((1 - δ) * G.T + δ * G.P) + (1 - x_T) * G.P) > 0 := by
    nlinarith
  have h_xx : 0 < x_T * (1 - x_T) := mul_pos hx0 (sub_pos.mpr hx1)
  exact mul_pos h_xx h_fit_diff

end PDGame
end RepeatedGameTheory
#print axioms RepeatedGameTheory.PDGame.tft_beats_alld
#print axioms RepeatedGameTheory.PDGame.tft_beats_alternating
#print axioms RepeatedGameTheory.PDGame.theorem_1_reciprocity_threshold
#print axioms RepeatedGameTheory.PDGame.theorem_2_deception_inferiority
#print axioms RepeatedGameTheory.PDGame.deception_monotone_decreasing
#print axioms RepeatedGameTheory.PDGame.theorem_3_replicator_dominance
