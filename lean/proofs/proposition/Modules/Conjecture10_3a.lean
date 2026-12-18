/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3a.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.

MIT License
Copyright (c) 2026 Kaan Basmacı

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Conjecture10_3a.Asymptotic
import Conjecture10_3a.Finite



/-- **Conjecture 10.3, Part (a) (Convention (A))**:
For every integer `m ≥ 1`, `|Q_eu^od(2*m)| > 5 * |Q_od^{eu,(A)}(2*m)|`. -/
theorem conjecture_10_3_a (m : Nat) (hm : m ≥ 1) :
    (Q_eu_od_list (2 * m)).length > 5 * (Q_od_eu_A_list (2 * m)).length := by
  have hred := C10_3a.q_eu_od_ge_add_p m
  have hp : (allPartitions m).length > 4 * (Q_od_eu_A_list (2 * m)).length := by
    by_cases h260 : m ≥ 260
    · exact C10_3a.p_gt_4_q_od_ge_260 m h260
    · exact C10_3a.p_gt_4_q_od_finite m hm (by omega)
  omega
