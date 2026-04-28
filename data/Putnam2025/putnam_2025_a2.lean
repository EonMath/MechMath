import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Classical Set Real

/--
Find the largest real number $a$ and the smallest real number $b$ such that
$$ax(\pi - x) \le \sin x \le bx(\pi - x)$$
for all $x$ in the interval $[0, \pi]$.
-/
theorem putnam_2025_a2 :
  IsGreatest {a : \u211d | \u2200 x \u2208 Icc 0 \u03c0, a * x * (\u03c0 - x) \u2264 sin x} (1 \/ \u03c0) \u2227
    IsLeast {b : \u211d | \u2200 x \u2208 Icc 0 \u03c0, b * x * (\u03c0 - x) \u2265 sin x} (4 \/ \u03c0 ^ 2) := by 
