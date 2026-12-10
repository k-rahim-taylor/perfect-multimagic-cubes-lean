// goldoval_studio.js : the Studio view beside the live view (K. Rahim Taylor, emerald observatory).
// The live view is real-time WebGL and keeps every slider. The Studio view shows the SAME shape and the same lines of equal
// sums, path-traced in Blender Cycles as faceted emerald (36 views, 10 degrees apart); drag to turn it.
// createStudio({ canvas, shapeId: () => id, clear: () => ({ right, left }) px to keep free, base })
//   -> { sync(), setVisible(bool), on }
// The page address may carry #studio=1 to open in the Studio view.
export function createStudio({ canvas, shapeId, clear = () => ({}), base = "./assets/studio/" }) {
  const css = document.createElement("style");
  css.textContent = `.gstudio{position:fixed;z-index:3;display:grid;place-items:center;background:#0c1012;cursor:grab;touch-action:none;user-select:none;overflow:hidden}
.gstudio[hidden],.gstudio-btn[hidden]{display:none}.gstudio:active{cursor:grabbing}
.gstudio img{height:min(100%,100vw);aspect-ratio:1;pointer-events:none;-webkit-mask-image:radial-gradient(closest-side,#000 78%,transparent 100%);mask-image:radial-gradient(closest-side,#000 78%,transparent 100%)}
.gstudio small{position:absolute;bottom:10px;left:0;right:0;text-align:center;font:11px/1.3 ui-monospace,monospace;color:#8fb8a4;letter-spacing:.04em;pointer-events:none}
.gstudio-btn{position:fixed;z-index:60;transform:translateX(-50%);font:600 12px/1 system-ui,sans-serif;letter-spacing:.03em;color:#d9ffe9;background:rgba(8,28,20,.86);border:1px solid #2f8f66;border-radius:999px;padding:8px 14px;cursor:pointer}
.gstudio-btn[aria-pressed=true]{background:#1c6b4a;border-color:#7dffc0}.gstudio-btn:disabled{opacity:.5;cursor:default}`;
  document.head.append(css);
  const box = document.createElement("div"), img = document.createElement("img"), cap = document.createElement("small"), btn = document.createElement("button");
  box.className = "gstudio"; box.hidden = true; img.alt = "Studio render of the current shape"; img.draggable = false;
  cap.textContent = "Studio render (Blender Cycles) of this shape and its lines of equal sums · drag to turn";
  box.append(img, cap); btn.className = "gstudio-btn"; btn.type = "button"; document.body.append(box, btn);
  let man = null, on = /[#&]studio=1/.test(location.hash), vis = true, id = "", n = 0, k = 0, frames = [], dragX = null, dragK = 0, idle = 0, acc = 0, last = performance.now();
  fetch(base + "manifest.json").then(r => r.ok ? r.json() : null).then(m => { man = m; sync(); }).catch(() => sync());
  const show = () => { if (n && frames[k % n]) img.src = frames[k % n].src; };
  function load() { frames = []; for (let i = 0; i < n; i++) { const im = new Image(); im.src = `${base}${id}/f${String(i).padStart(2, "0")}.jpg`; frames.push(im); } k = 0; show(); }
  function place() { const r = canvas.getBoundingClientRect(), c = clear(), L = r.left + (c.left || 0), W = Math.max(120, r.width - (c.left || 0) - (c.right || 0));
    Object.assign(box.style, { left: L + "px", top: r.top + "px", width: W + "px", height: r.height + "px" });
    Object.assign(btn.style, { left: L + W / 2 + "px", top: r.top + 72 + "px" }); }
  function sync() { const nid = shapeId(), has = !!(man && man.frames && man.frames[nid] > 0);
    if (nid !== id) { id = nid; n = has ? man.frames[id] : 0; frames = []; if (on && n) load(); } else if (has && !n) { n = man.frames[id]; if (on) load(); }
    box.hidden = !(on && vis && n); btn.hidden = !vis || !n; btn.disabled = !n;   // no turntable for this shape yet: no button btn.setAttribute("aria-pressed", String(on && !!n));
    btn.textContent = !n ? "Studio view: not rendered yet for this shape" : on ? "Studio view · back to Live" : "Studio view"; place(); }
  btn.onclick = () => { on = !on; if (on && n && !frames.length) load(); sync(); };
  box.addEventListener("pointerdown", e => { dragX = e.clientX; dragK = k; idle = 0; box.setPointerCapture(e.pointerId); });
  box.addEventListener("pointermove", e => { if (dragX === null || !n) return; k = ((dragK - Math.round((e.clientX - dragX) / 14)) % n + n) % n; idle = 0; show(); });
  const up = () => { dragX = null; }; box.addEventListener("pointerup", up); box.addEventListener("pointercancel", up);
  window.addEventListener("resize", place);
  (function tick() { const now = performance.now(), dt = Math.min(.25, (now - last) / 1000); last = now;
    if (on && vis && n && dragX === null) { idle += dt; if (idle > 2.5) { acc += dt; if (acc > .16) { acc = 0; k = (k + 1) % n; show(); } } }
    requestAnimationFrame(tick); })();
  sync();
  return { sync, setVisible(v) { v = !!v; if (v !== vis) { vis = v; sync(); } }, get on() { return on; } };
}
