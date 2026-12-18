/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3a.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.
Simplified proof steps and updated Lean lemmas where needed.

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

import Conjecture10_3a.Defs
import Conjecture10_3a.Reduction

/-!
# DP Formula for `p(m)` and `q_od^{eu,(A)}(2m)` (for the finite range `1 ≤ m ≤ 259`)

Proves:
- `p_le k m := (partsLE m k).length` satisfies the standard DP recurrence `p_le_recurrence`.
- `p_le_le_allPartitions`: `p_le k m ≤ (allPartitions m).length`.
- `q_od_le_dpSum`: `(Q_od_eu_A_list (2 * m)).length ≤ q_od_dpSum m`, where
  `q_od_dpSum m = ∑_{1 ≤ r ≤ m} ∑_{2*r ≤ L ≤ m} (if L*(2*r+1) ≤ m + 2*r^2 then p_le L (m + 2*r^2 - L*(2*r+1)) else 0)`.
-/

namespace C10_3a

/-! ## `p_le k m` and its DP recurrence -/

def p_le (k m : Nat) : Nat := (partsLE m k).length

theorem p_le_zero_m (k : Nat) : p_le k 0 = 1 := by
  unfold p_le; rw [partsLE]; rfl

theorem p_le_zero_k (m : Nat) (hm : m ≥ 1) : p_le 0 m = 0 := by
  unfold p_le
  cases m with
  | zero => omega
  | succ m' => rw [partsLE]; simp

theorem p_le_le_allPartitions (k m : Nat) : p_le k m ≤ (allPartitions m).length := by
  unfold p_le allPartitions
  apply length_le_of_nodup_subset (nodup_partsLE m k)
  intro l hl
  rw [mem_partsLE] at hl ⊢
  refine ⟨hl.1, fun x hx => ⟨(hl.2.1 x hx).1, ?_⟩, hl.2.2⟩
  rw [← hl.2.2]; exact le_sum_of_mem hx

theorem p_le_recurrence (k m : Nat) :
    p_le (k + 1) m = p_le k m + if m ≥ k + 1 then p_le (k + 1) (m - (k + 1)) else 0 := by
  unfold p_le
  let hasK := (partsLE m (k + 1)).filter (fun l => decide (k + 1 ∈ l))
  let noK  := (partsLE m (k + 1)).filter (fun l => !decide (k + 1 ∈ l))
  have hsplit : (partsLE m (k + 1)).length = noK.length + hasK.length := by
    have : ∀ (L : List (List Nat)) (p : List Nat → Bool),
        L.length = (L.filter (fun x => !p x)).length + (L.filter p).length := by
      intro L p; induction L with
      | nil => simp
      | cons a t ih => simp only [List.length_cons, List.filter_cons]; cases p a <;> simp <;> omega
    exact this (partsLE m (k + 1)) (fun l => decide (k + 1 ∈ l))
  have hnoK : noK.length = (partsLE m k).length := by
    apply length_eq_of_mem_iff ((nodup_partsLE m (k + 1)).filter _) (nodup_partsLE m k)
    intro l
    simp only [List.mem_filter, mem_partsLE, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
      refine ⟨h1, fun x hx => ⟨(h2 x hx).1, ?_⟩, h3⟩
      have := (h2 x hx).2
      by_cases hEq : x = k + 1
      · subst hEq; exact absurd hx hnot
      · omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, fun x hx => ⟨(h2 x hx).1, by have := (h2 x hx).2; omega⟩, h3⟩, ?_⟩
      intro hmem; have := (h2 (k + 1) hmem).2; omega
  have hhasK : hasK.length = if m ≥ k + 1 then (partsLE (m - (k + 1)) (k + 1)).length else 0 := by
    by_cases hge : m ≥ k + 1
    · rw [ite_eq_left hge]
      have hmap_nd : ((partsLE (m - (k + 1)) (k + 1)).map (fun l => (k + 1) :: l)).Nodup :=
        nodup_map_of_injOn (nodup_partsLE _ _) (fun _ _ _ _ h => (List.cons.inj h).2)
      rw [← List.length_map (f := fun l => (k + 1) :: l) (as := partsLE (m - (k + 1)) (k + 1))]
      apply length_eq_of_mem_iff ((nodup_partsLE m (k + 1)).filter _) hmap_nd
      intro l
      simp only [List.mem_filter, mem_partsLE, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hmem⟩
        cases l with
        | nil => simp at hmem
        | cons a t =>
          rw [List.pairwise_cons] at h1
          have ha_le : a ≤ k + 1 := (h2 a (by simp)).2
          have ha_ge : a ≥ k + 1 := by
            simp only [List.mem_cons] at hmem
            rcases hmem with hEq | ht
            · omega
            · exact h1.1 (k + 1) ht
          have ha : a = k + 1 := by omega
          subst ha
          refine ⟨t, ⟨h1.2, fun x hx => h2 x (by simp [hx]), by simp at h3; omega⟩, rfl⟩
      · rintro ⟨t, ⟨h1, h2, h3⟩, rfl⟩
        refine ⟨⟨List.pairwise_cons.2 ⟨fun x hx => (h2 x hx).2, h1⟩, ?_, by simp; omega⟩, by simp⟩
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact h2 x hx
    · rw [ite_eq_right hge]
      have hnil : hasK = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro l hl
        simp only [hasK, List.mem_filter, mem_partsLE, decide_eq_true_eq] at hl
        have := le_sum_of_mem hl.2
        omega
      rw [hnil]; rfl
  omega

theorem p_le_eq_cap (k m : Nat) (hmk : m ≤ k) : p_le k m = p_le m m := by
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hEq : m = k + 1
    · subst hEq; rfl
    · rw [p_le_recurrence, ite_eq_right (by omega), Nat.add_zero, ih (by omega)]

/-! ## Weakly decreasing sequences of length `L` and sum `W`: count = `p_le L W` -/

def seqsInc : Nat → Nat → List (List Nat)
  | 0 => fun W => if W = 0 then [[]] else []
  | m + 1 => seqsStep m (seqsInc m)
where
  seqsStep (m : Nat) (prev : Nat → List (List Nat)) (W : Nat) : List (List Nat) :=
    (prev W).map (0 :: ·) ++
      (if _h : m + 1 ≤ W then (seqsStep m prev (W - (m + 1))).map (·.map (· + 1)) else [])
  termination_by W
  decreasing_by omega

theorem seqsStep_eq (m : Nat) (prev : Nat → List (List Nat)) (W : Nat) :
    seqsInc.seqsStep m prev W = (prev W).map (0 :: ·) ++
      (if m + 1 ≤ W then (seqsInc.seqsStep m prev (W - (m + 1))).map (·.map (· + 1)) else []) := by
  rw [seqsInc.seqsStep, dite_eq_ite]

theorem sum_map_succ (l : List Nat) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega

theorem map_succ_pred (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : (l.map (· - 1)).map (· + 1) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.mem_cons] at h ⊢
    rw [ih (fun x hx => h x (Or.inr hx))]
    have := h a (Or.inl rfl); congr 1; omega

theorem length_le_sum_of_pos (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.mem_cons] at h
    simp only [List.length_cons, List.sum_cons]
    have := ih (fun x hx => h x (Or.inr hx)); have := h a (Or.inl rfl); omega

theorem mem_seqsInc (m W : Nat) (l : List Nat) :
    l ∈ seqsInc m W ↔ l.length = m ∧ l.Pairwise (· ≤ ·) ∧ l.sum = W := by
  induction m generalizing W l with
  | zero =>
    simp only [seqsInc]
    cases l with
    | nil => split <;> simp_all <;> omega
    | cons a t => split <;> simp
  | succ m ih =>
    simp only [seqsInc]
    induction W using Nat.strongRecOn generalizing l with
    | _ W ihW =>
      rw [seqsStep_eq, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨l', hl', rfl⟩ | h)
        · rw [ih] at hl'
          obtain ⟨h1, h2, h3⟩ := hl'
          refine ⟨by simp [h1], List.pairwise_cons.2 ⟨fun _ _ => Nat.zero_le _, h2⟩, by simp [h3]⟩
        · split at h
          · rename_i hle
            rw [List.mem_map] at h
            obtain ⟨l', hl', rfl⟩ := h
            rw [ihW (W - (m + 1)) (by omega)] at hl'
            obtain ⟨h1, h2, h3⟩ := hl'
            refine ⟨by simp [h1], ?_, ?_⟩
            · rw [List.pairwise_map]; exact h2.imp (fun h => by omega)
            · rw [sum_map_succ, h1, h3]; omega
          · simp at h
      · rintro ⟨h1, h2, h3⟩
        cases l with
        | nil => simp at h1
        | cons x t =>
          rw [List.pairwise_cons] at h2
          by_cases hx : x = 0
          · subst hx; left; refine ⟨t, ?_, rfl⟩; rw [ih]
            simp only [List.length_cons, List.sum_cons] at h1 h3
            exact ⟨by omega, h2.2, by omega⟩
          · right
            have hpos : ∀ y ∈ x :: t, 1 ≤ y := by
              intro y hy; simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · omega
              · have := h2.1 y hy; omega
            have hlen := length_le_sum_of_pos _ hpos
            simp only [List.length_cons] at hlen h1
            rw [ite_eq_left (by omega), List.mem_map]
            refine ⟨(x :: t).map (· - 1), ?_, map_succ_pred _ hpos⟩
            rw [ihW (W - (m + 1)) (by omega)]
            have hs := sum_map_succ ((x :: t).map (· - 1))
            rw [map_succ_pred _ hpos] at hs
            simp only [List.length_map, List.length_cons] at hs
            refine ⟨by simp [h1], ?_, by omega⟩
            rw [List.pairwise_map]; exact (List.pairwise_cons.2 h2).imp (fun h => by omega)

theorem length_seqsInc (m W : Nat) : (seqsInc m W).length = p_le m W := by
  induction m generalizing W with
  | zero =>
    simp only [seqsInc]
    cases W with
    | zero => simp [p_le_zero_m]
    | succ W' => simp [p_le_zero_k (W' + 1) (by omega)]
  | succ m ih =>
    simp only [seqsInc]
    induction W using Nat.strongRecOn with
    | _ W ihW =>
      rw [seqsStep_eq, p_le_recurrence, List.length_append, List.length_map, ih]
      split
      · rw [List.length_map, ihW (W - (m + 1)) (by omega)]
      · rfl

def seqsDec (m W : Nat) : List (List Nat) := (seqsInc m W).map List.reverse

theorem mem_seqsDec {m W : Nat} {l : List Nat} :
    l ∈ seqsDec m W ↔ l.length = m ∧ l.Pairwise (· ≥ ·) ∧ l.sum = W := by
  unfold seqsDec; rw [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    rw [mem_seqsInc] at hl'
    exact ⟨by simp [hl'.1], by rw [List.pairwise_reverse]; exact hl'.2.1.imp (fun h => h), by rw [List.sum_reverse, hl'.2.2]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨l.reverse, ?_, List.reverse_reverse l⟩
    rw [mem_seqsInc]
    exact ⟨by simp [h1], by rw [List.pairwise_reverse]; exact h2.imp (fun h => h), by rw [List.sum_reverse, h3]⟩

theorem length_seqsDec (m W : Nat) : (seqsDec m W).length = p_le m W := by
  unfold seqsDec; rw [List.length_map, length_seqsInc]

/-! ## Injection from `Q_od^{eu,(A)}(2m)` into `∑_{r, L} seqsDec L W` -/

/-- Inverse of stair encoding on odd parts `o₁ > ... > o_k ≥ 3`:
`z_i = (o_i - 3 - 2*(k - 1 - i)) / 2`, weakly decreasing. -/
def oddToZ : List Nat → List Nat
  | [] => []
  | o :: os => ((o - 2 * os.length - 3) / 2) :: oddToZ os

def zToOdd : List Nat → List Nat
  | [] => []
  | z :: zs => (2 * z + 2 * zs.length + 3) :: zToOdd zs

theorem length_oddToZ (l : List Nat) : (oddToZ l).length = l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [oddToZ, ih]

theorem zToOdd_oddToZ (l : List Nat) (hdist : l.Pairwise (· > ·))
    (hodd : ∀ o ∈ l, o % 2 = 1) (hge3 : ∀ o ∈ l, o ≥ 3) :
    zToOdd (oddToZ l) = l := by
  induction l with
  | nil => rfl
  | cons o os ih =>
    rw [List.pairwise_cons] at hdist
    have ho_ge := odd_strict_lower (o :: os) (List.pairwise_cons.2 hdist) hodd hge3 o os rfl
    have ho_odd := hodd o (by simp)
    simp only [oddToZ, zToOdd, length_oddToZ,
      ih hdist.2 (fun x hx => hodd x (by simp [hx])) (fun x hx => hge3 x (by simp [hx]))]
    congr 1; omega

theorem oddToZ_props (l : List Nat) (hdist : l.Pairwise (· > ·))
    (hodd : ∀ o ∈ l, o % 2 = 1) (hge3 : ∀ o ∈ l, o ≥ 3) :
    (oddToZ l).Pairwise (· ≥ ·) ∧
    2 * (oddToZ l).sum + l.length * l.length + 2 * l.length = l.sum := by
  induction l with
  | nil => simp [oddToZ]
  | cons o os ih =>
    rw [List.pairwise_cons] at hdist
    have ho_ge := odd_strict_lower (o :: os) (List.pairwise_cons.2 hdist) hodd hge3 o os rfl
    have ho_odd := hodd o (by simp)
    have ⟨hpw, hsum⟩ := ih hdist.2 (fun x hx => hodd x (by simp [hx])) (fun x hx => hge3 x (by simp [hx]))
    refine ⟨?_, ?_⟩
    · simp only [oddToZ, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro z hz
      cases os with
      | nil => simp [oddToZ] at hz
      | cons o2 os' =>
        simp only [oddToZ, List.mem_cons] at hz
        have ho12 := hdist.1 o2 (by simp)
        have ho2_odd := hodd o2 (by simp)
        have ho2_ge := odd_strict_lower (o2 :: os') hdist.2 (fun x hx => hodd x (by simp [hx]))
          (fun x hx => hge3 x (by simp [hx])) o2 os' rfl
        simp only [List.length_cons]
        rcases hz with rfl | hz
        · omega
        · simp only [oddToZ, List.pairwise_cons] at hpw
          have := hpw.1 z hz; omega
    · simp only [oddToZ, List.sum_cons, List.length_cons]
      have hsq : (os.length + 1) * (os.length + 1) = os.length * os.length + 2 * os.length + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

def encodeQodDP (l : List Nat) : Nat × Nat × List Nat :=
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  let r := O.length / 2
  let P := E.map (fun e => (e - 4 * r - 2) / 2)
  let Z := oddToZ O
  (r, l.length, P ++ Z)

def decodeQodDP (r : Nat) (ρ : List Nat) : List Nat :=
  let P := ρ.take (ρ.length - 2 * r)
  let Z := ρ.drop (ρ.length - 2 * r)
  P.map (fun p => 2 * p + 4 * r + 2) ++ zToOdd Z

theorem sum_mod2_eq_odd_cnt (l : List Nat) :
    l.sum % 2 = (l.filter (fun x => x % 2 == 1)).length % 2 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.sum_cons, List.filter_cons]
    by_cases hx : x % 2 = 1
    · have h1 : (x % 2 == 1) = true := by simp [hx]
      simp only [h1, ite_true, List.length_cons]; omega
    · have h1 : (x % 2 == 1) = false := by simp; omega
      simp only [h1, Bool.false_eq_true, ite_false]; omega

theorem decode_encodeQodDP (m : Nat) (l : List Nat) (hl : l ∈ Q_od_eu_A_list (2 * m)) :
    let t := encodeQodDP l
    decodeQodDP t.1 t.2.2 = l ∧
    1 ≤ t.1 ∧ 2 * t.1 ≤ t.2.1 ∧ t.2.1 ≤ m ∧
    t.2.1 * (2 * t.1 + 1) ≤ m + 2 * t.1 * t.1 ∧
    t.2.2 ∈ seqsDec t.2.1 (m + 2 * t.1 * t.1 - t.2.1 * (2 * t.1 + 1)) := by
  rw [mem_Q_od_eu_A_list] at hl
  obtain ⟨⟨hdec, hge1, hsum⟩, hge2, hOdist, hsep, ⟨o0, ho0, ho0p⟩⟩ := hl
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  have hsplit : l = E ++ O := split_parity_append l 0 hdec
    (fun a ha hpa b hb hpb => hsep a ha (by omega) b hb (by omega))
  have hOev : O.length % 2 = 0 := by
    have h1 := sum_mod2_eq_odd_cnt l; rw [hsum] at h1
    change (l.filter (fun x => x % 2 == 1)).length % 2 = 0; omega
  have hOpos : 0 < O.length := by
    have hm : o0 ∈ O := List.mem_filter.2 ⟨ho0, by simp [ho0p]⟩
    cases h : O with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
  let r := O.length / 2
  have hr1 : 1 ≤ r := by omega
  have hOlen : O.length = 2 * r := by omega
  have hEdec : E.Pairwise (· ≥ ·) := hdec.filter _
  have hEev : ∀ e ∈ E, e % 2 = 0 := fun e he => by simp only [E, List.mem_filter, beq_iff_eq] at he; exact he.2
  have hOodd : ∀ o ∈ O, o % 2 = 1 := fun o ho => by simp only [O, List.mem_filter, beq_iff_eq] at ho; exact ho.2
  have hOge3 : ∀ o ∈ O, o ≥ 3 := fun o ho => by have := hge2 o (List.mem_filter.1 ho).1; have := hOodd o ho; omega
  have hOmax_ge : ∀ o ∈ O, ∃ o1 ∈ O, o1 ≥ 4 * r + 1 := by
    intro _ _
    cases hO : O with
    | nil => rw [hO] at hOpos; simp at hOpos
    | cons o1 os =>
      have h1 := odd_strict_lower (o1 :: os) (hO ▸ hOdist) (fun x hx => hOodd x (by simp [hO, hx]))
        (fun x hx => hOge3 x (by simp [hO, hx])) o1 os rfl
      have hlen : os.length + 1 = 2 * r := by rw [← List.length_cons, ← hO, hOlen]
      exact ⟨o1, by simp, by omega⟩
  have hEge : ∀ e ∈ E, e ≥ 4 * r + 2 := by
    intro e he
    have ho0_in : o0 ∈ O := List.mem_filter.2 ⟨ho0, by simp [ho0p]⟩
    obtain ⟨o1, ho1, ho1_ge⟩ := hOmax_ge o0 ho0_in
    have hgt := hsep e (List.mem_filter.1 he).1 (hEev e he) o1 (List.mem_filter.1 ho1).1 (hOodd o1 ho1)
    have hev := hEev e he
    omega
  let P := E.map (fun e => (e - 4 * r - 2) / 2)
  let Z := oddToZ O
  have hPlen : P.length = E.length := List.length_map ..
  have hZlen : Z.length = 2 * r := by simp [Z, length_oddToZ, hOlen]
  have hLlen : l.length = E.length + 2 * r := by
    conv => lhs; rw [hsplit]; rw [List.length_append, hOlen]
  have hLle_m : l.length ≤ m := by
    have : ∀ (xs : List Nat), (∀ x ∈ xs, x ≥ 2) → 2 * xs.length ≤ xs.sum := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons a t ih => simp only [List.length_cons, List.sum_cons]; have := hxs a (by simp); have := ih (fun y hy => hxs y (by simp [hy])); omega
    have := this l hge2; omega
  have hPmap : P.map (fun p => 2 * p + 4 * r + 2) = E := by
    simp only [P, List.map_map]
    have : ∀ (xs : List Nat), (∀ e ∈ xs, e % 2 = 0 ∧ e ≥ 4 * r + 2) →
        xs.map ((fun p => 2 * p + 4 * r + 2) ∘ (fun e => (e - 4 * r - 2) / 2)) = xs := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, Function.comp]
        rw [ih (fun y hy => hxs y (by simp [hy]))]
        have := hxs a (by simp); congr 1; omega
    exact this E (fun e he => ⟨hEev e he, hEge e he⟩)
  have hdec_eq : decodeQodDP r (P ++ Z) = l := by
    unfold decodeQodDP
    have hsub : (P ++ Z).length - 2 * r = P.length := by simp [hPlen, hZlen]
    rw [hsub, List.take_left' rfl, List.drop_left' rfl]
    dsimp only
    rw [hPmap, zToOdd_oddToZ O hOdist hOodd hOge3, ← hsplit]
  have ⟨hZpw, hZsum⟩ := oddToZ_props O hOdist hOodd hOge3
  have hPpw : P.Pairwise (· ≥ ·) := by
    simp only [P, List.pairwise_map]; exact hEdec.imp (fun h => by omega)
  have hPZpw : (P ++ Z).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hPpw, hZpw, ?_⟩
    intro p hp z hz
    simp only [P, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    cases hO : O with
    | nil => rw [hO] at hOpos; simp at hOpos
    | cons o1 os =>
      have hgt := hsep e (List.mem_filter.1 he).1 (hEev e he) o1 (List.mem_filter.1 (by simp [hO] : o1 ∈ O)).1
        (hOodd o1 (by simp [hO]))
      have hev := hEev e he
      have ho1_odd := hOodd o1 (by simp [hO])
      have hlen : os.length + 1 = 2 * r := by rw [← List.length_cons, ← hO, hOlen]
      have hz_le : z ≤ (o1 - 2 * os.length - 3) / 2 := by
        simp only [Z, hO, oddToZ, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Nat.le_refl _
        · simp only [hO, oddToZ, List.pairwise_cons] at hZpw
          exact hZpw.1 z hz
      omega
  have hPsum : 2 * P.sum + E.length * (4 * r + 2) = E.sum := by
    have : ∀ (xs : List Nat), (∀ e ∈ xs, e % 2 = 0 ∧ e ≥ 4 * r + 2) →
        2 * (xs.map (fun e => (e - 4 * r - 2) / 2)).sum + xs.length * (4 * r + 2) = xs.sum := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hxs a (by simp)
        have := ih (fun y hy => hxs y (by simp [hy]))
        omega
    exact this E (fun e he => ⟨hEev e he, hEge e he⟩)
  have hlsum : l.sum = E.sum + O.sum := by conv => lhs; rw [hsplit]; rw [List.sum_append]
  have htot : (P ++ Z).sum + l.length * (2 * r + 1) = m + 2 * r * r := by
    rw [hOlen] at hZsum
    rw [List.sum_append, hLlen]
    have hmul : (E.length + 2 * r) * (2 * r + 1) = E.length * (2 * r + 1) + 2 * r * (2 * r + 1) :=
      Nat.add_mul _ _ _
    have h2 : 2 * (E.length * (2 * r + 1)) = E.length * (4 * r + 2) := by
      rw [Nat.mul_comm 2, Nat.mul_assoc]; congr 1; omega
    have h3 : 2 * r * (2 * r + 1) = 4 * (r * r) + 2 * r := by
      rw [Nat.mul_add, Nat.mul_one]
      have : (2 * r) * (2 * r) = 4 * (r * r) := by
        calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
          _ = 2 * (2 * (r * r)) := by rw [Nat.mul_left_comm r 2 r]
          _ = 4 * (r * r) := (Nat.mul_assoc 2 2 (r * r)).symm
      rw [this]
    have h4 : (2 * r) * (2 * r) = 4 * (r * r) := by
      calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc 2 r (2 * r)
        _ = 2 * (2 * (r * r)) := by rw [Nat.mul_left_comm r 2 r]
        _ = 4 * (r * r) := (Nat.mul_assoc 2 2 (r * r)).symm
    have h5 : 2 * r * r = 2 * (r * r) := Nat.mul_assoc 2 r r
    change 2 * Z.sum + (2 * r) * (2 * r) + 2 * (2 * r) = O.sum at hZsum
    omega
  change decodeQodDP r (P ++ Z) = l ∧ 1 ≤ r ∧ 2 * r ≤ l.length ∧ l.length ≤ m ∧
    l.length * (2 * r + 1) ≤ m + 2 * r * r ∧
    (P ++ Z) ∈ seqsDec l.length (m + 2 * r * r - l.length * (2 * r + 1))
  refine ⟨hdec_eq, hr1, by omega, hLle_m, by omega, ?_⟩
  rw [mem_seqsDec]
  exact ⟨by simp [hPlen, hZlen, hLlen], hPZpw, by omega⟩

def q_od_dpSum (m : Nat) : Nat :=
  ((List.range m).map (fun r0 =>
    let r := r0 + 1
    ((List.range (m + 1)).map (fun L =>
      if 2 * r ≤ L ∧ L * (2 * r + 1) ≤ m + 2 * r * r then
        p_le L (m + 2 * r * r - L * (2 * r + 1))
      else 0)).sum)).sum

/-- Upper bound: `q_od^{eu,(A)}(2m) ≤ q_od_dpSum m`. -/
theorem q_od_le_dpSum (m : Nat) :
    (Q_od_eu_A_list (2 * m)).length ≤ q_od_dpSum m := by
  let target := (List.range m).flatMap (fun r0 =>
    let r := r0 + 1
    (List.range (m + 1)).flatMap (fun L =>
      if 2 * r ≤ L ∧ L * (2 * r + 1) ≤ m + 2 * r * r then
        (seqsDec L (m + 2 * r * r - L * (2 * r + 1))).map (fun ρ => (r, L, ρ))
      else []))
  have htarget_len : target.length = q_od_dpSum m := by
    have hfm : ∀ {α β : Type} (l : List α) (f : α → List β),
        (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
      intro α β l f; induction l with | nil => simp | cons a t ih => simp [List.flatMap_cons, ih]
    simp only [target, q_od_dpSum, hfm]
    congr 1; apply List.map_congr_left; intro r0 _
    congr 1; apply List.map_congr_left; intro L _
    split
    · rw [List.length_map, length_seqsDec]
    · rfl
  have hinj : ∀ l₁ ∈ Q_od_eu_A_list (2 * m), ∀ l₂ ∈ Q_od_eu_A_list (2 * m),
      encodeQodDP l₁ = encodeQodDP l₂ → l₁ = l₂ := by
    intro l₁ h₁ l₂ h₂ heq
    have hd1 := (decode_encodeQodDP m l₁ h₁).1
    have hd2 := (decode_encodeQodDP m l₂ h₂).1
    have h1r : (encodeQodDP l₁).1 = (encodeQodDP l₂).1 := congrArg Prod.fst heq
    have h1ρ : (encodeQodDP l₁).2.2 = (encodeQodDP l₂).2.2 := congrArg (fun p => p.2.2) heq
    rw [← hd1, ← hd2, h1r, h1ρ]
  have hsub : ∀ t ∈ (Q_od_eu_A_list (2 * m)).map encodeQodDP, t ∈ target := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨l, hl, rfl⟩ := ht
    have ⟨_, hr1, h2rL, hLm, hle, hmem⟩ := decode_encodeQodDP m l hl
    simp only [target, List.mem_flatMap, List.mem_range]
    refine ⟨(encodeQodDP l).1 - 1, by omega, (encodeQodDP l).2.1, by omega, ?_⟩
    have hr_eq : (encodeQodDP l).1 - 1 + 1 = (encodeQodDP l).1 := by omega
    rw [hr_eq, ite_eq_left ⟨h2rL, hle⟩, List.mem_map]
    exact ⟨(encodeQodDP l).2.2, hmem, rfl⟩
  have hle := length_le_of_nodup_subset (nodup_map_of_injOn (nodup_Q_od_eu_A_list (2 * m)) hinj) hsub
  rw [List.length_map, htarget_len] at hle
  exact hle

end C10_3a
