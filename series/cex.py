import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools, random
from series import counts
random.seed(7); seen = {}
for t in range(4000):
    nums = sorted(random.sample(range(1, 40), 9))
    if sum(nums) % 3: continue
    ns, _, pairs, semi, magic = counts(nums, 3)
    key = ns
    for (other, osemi, omagic) in seen.get(key, []):
        if (osemi, omagic) != (semi, magic):
            print(f"SAME number of magic series ({ns}) but different squares:\n  {other}: semi-magic {osemi}, magic {omagic}\n  {nums}: semi-magic {semi}, magic {magic}")
            raise SystemExit
    seen.setdefault(key, []).append((nums, semi, magic))
