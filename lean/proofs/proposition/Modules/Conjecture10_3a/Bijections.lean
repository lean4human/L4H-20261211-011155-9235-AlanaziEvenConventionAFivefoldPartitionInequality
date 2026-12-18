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
# Lemmas A1 and A2 for Conjecture 10.3, Part (a)

- **Lemma A1** (`q_od_eq_sum_V`):
  `(Q_od_eu_A_list (2 * m)).length = ((P_ge2_inc m).map vCount).sum`.
- **Lemma A2** (`p_sub_one_eq_sum_fibre`):
  For `m ≥ 2`,
  `(allPartitions m).length = 1 + ((P_ge2_inc m).map (fun π => (π.headD 0 - 1) * distinctCount π)).sum`.
-/

namespace C10_3a

/-! ## Helpers: `flatMap` length & nodup -/

theorem length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp),
      ih hl.2 (fun b hb => hf b (by simp [hb]))
        (fun b hb c hc hne => hdisj b (by simp [hb]) c (by simp [hc]) hne), ?_⟩
    intro x hx y hy heq
    subst heq
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hxb⟩ := hy
    have hne : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hne x hx hxb

/-! ## Lemma A1: Bijection `Q_od^{eu,(A)}(2m) ↔ {(π, k) : π ∈ P_ge2_inc m, k ∈ V(π)}` -/

def isValidK (π : List Nat) (k : Nat) : Bool :=
  decide (1 ≤ k ∧ 2 * k ≤ π.length ∧ π[0]?.getD 0 ≥ k + 1 ∧
    (2 * k = π.length ∨ π[2 * k]?.getD 0 ≥ π[2 * k - 1]?.getD 0 + k))

def Vlist (π : List Nat) : List Nat :=
  (List.range (π.length / 2 + 1)).filter (isValidK π)

def vCount (π : List Nat) : Nat := (Vlist π).length

theorem mem_Vlist {π : List Nat} {k : Nat} :
    k ∈ Vlist π ↔ 1 ≤ k ∧ 2 * k ≤ π.length ∧ π[0]?.getD 0 ≥ k + 1 ∧
      (2 * k = π.length ∨ π[2 * k]?.getD 0 ≥ π[2 * k - 1]?.getD 0 + k) := by
  unfold Vlist isValidK
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by omega, h⟩

theorem nodup_Vlist (π : List Nat) : (Vlist π).Nodup :=
  List.nodup_range.filter _

/-- Map weakly increasing `[B_{2k}, ..., B_1]` (indexed by `j = 0 .. 2k-1`) to
strictly increasing odd parts `[2*(B_{2k}+0-k)+1, ..., 2*(B_1+(2k-1)-k)+1]`. -/
def toOddInc (k : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, b :: bs => (2 * (b + j - k) + 1) :: toOddInc k (j + 1) bs

/-- Inverse map from strictly increasing odd parts `[o_{2k}, ..., o_1]` to `[B_{2k}, ..., B_1]`. -/
def fromOddInc (k : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, o :: os => ((o - 1) / 2 + k - j) :: fromOddInc k (j + 1) os

theorem length_toOddInc (k j : Nat) (l : List Nat) : (toOddInc k j l).length = l.length := by
  induction l generalizing j with
  | nil => rfl
  | cons _ _ ih => simp [toOddInc, ih]

theorem length_fromOddInc (k j : Nat) (l : List Nat) : (fromOddInc k j l).length = l.length := by
  induction l generalizing j with
  | nil => rfl
  | cons _ _ ih => simp [fromOddInc, ih]

theorem fromOddInc_toOddInc (k j : Nat) (l : List Nat) (hl : ∀ b ∈ l, b + j ≥ k + 1) :
    fromOddInc k j (toOddInc k j l) = l := by
  induction l generalizing j with
  | nil => rfl
  | cons b bs ih =>
    have hb := hl b (by simp)
    simp only [toOddInc, fromOddInc]
    rw [ih (j + 1) (fun x hx => by have := hl x (by simp [hx]); omega)]
    congr 1; omega

theorem toOddInc_fromOddInc (k j : Nat) (l : List Nat)
    (hinc : l.Pairwise (· < ·)) (hodd : ∀ o ∈ l, o % 2 = 1)
    (hge : ∀ o ∈ l, o ≥ 2 * j + 3) :
    toOddInc k j (fromOddInc k j l) = l := by
  induction l generalizing j with
  | nil => rfl
  | cons o os ih =>
    rw [List.pairwise_cons] at hinc
    have ho_odd := hodd o (by simp)
    have ho_ge := hge o (by simp)
    simp only [fromOddInc, toOddInc]
    rw [ih (j + 1) hinc.2 (fun x hx => hodd x (by simp [hx])) (fun x hx => by
      have hox := hinc.1 x hx
      have hx_odd := hodd x (by simp [hx])
      omega)]
    congr 1; omega

theorem toOddInc_props (k j : Nat) (l : List Nat)
    (hinc : l.Pairwise (· ≤ ·)) (hl : ∀ b ∈ l, b + j ≥ k + 1) :
    (toOddInc k j l).Pairwise (· < ·) ∧
    (∀ o ∈ toOddInc k j l, o % 2 = 1 ∧ o ≥ 3) := by
  exact ⟨by
    induction l generalizing j with
    | nil => simp [toOddInc]
    | cons b bs ih =>
      rw [List.pairwise_cons] at hinc
      have hb := hl b (by simp)
      simp only [toOddInc, List.pairwise_cons]
      refine ⟨?_, ih (j + 1) hinc.2 (fun x hx => by have := hl x (by simp [hx]); omega)⟩
      intro y hy
      have hlb : ∀ (j' : Nat) (zs : List Nat), j' ≥ j + 1 → (∀ z ∈ zs, b ≤ z) →
          ∀ y ∈ toOddInc k j' zs, 2 * (b + j - k) + 1 < y := by
        intro j' zs hj' hbz
        induction zs generalizing j' with
        | nil => simp [toOddInc]
        | cons z zs' ihz =>
          intro y' hy'
          simp only [toOddInc, List.mem_cons] at hy'
          rcases hy' with rfl | hy'
          · have := hbz z (by simp); omega
          · exact ihz (j' + 1) (by omega) (fun w hw => hbz w (by simp [hw])) y' hy'
      exact hlb (j + 1) bs (Nat.le_refl _) hinc.1 y hy,
    by
      induction l generalizing j with
      | nil => simp [toOddInc]
      | cons b bs ih =>
        rw [List.pairwise_cons] at hinc
        intro o ho
        simp only [toOddInc, List.mem_cons] at ho
        rcases ho with rfl | ho
        · have := hl b (by simp); omega
        · exact ih (j + 1) hinc.2 (fun x hx => by have := hl x (by simp [hx]); omega) o ho⟩

theorem toOddInc_ub (k j : Nat) (l : List Nat) (M : Nat) (hM : ∀ b ∈ l, b ≤ M) :
    ∀ o ∈ toOddInc k j l, o ≤ 2 * (M + j + l.length - 1 - k) + 1 := by
  induction l generalizing j with
  | nil => simp [toOddInc]
  | cons b bs ih =>
    intro o ho
    simp only [toOddInc, List.mem_cons] at ho
    rcases ho with rfl | ho
    · have := hM b (by simp); simp; omega
    · have := ih (j + 1) (fun x hx => hM x (by simp [hx])) o ho
      simp only [List.length_cons]; omega

theorem sum_toOddInc (k j : Nat) (l : List Nat) (hl : ∀ b ∈ l, b + j ≥ k + 1) :
    (toOddInc k j l).sum + 2 * k * l.length =
    2 * l.sum + 2 * j * l.length + l.length * l.length := by
  induction l generalizing j with
  | nil => simp [toOddInc]
  | cons b bs ih =>
    have hb := hl b (by simp)
    have hrec := ih (j + 1) (fun x hx => by have := hl x (by simp [hx]); omega)
    simp only [toOddInc, List.sum_cons, List.length_cons]
    have h1 : 2 * k * (bs.length + 1) = 2 * k * bs.length + 2 * k := by rw [Nat.mul_add, Nat.mul_one]
    have h2 : 2 * (j + 1) * bs.length = 2 * j * bs.length + 2 * bs.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have h3 : 2 * j * (bs.length + 1) = 2 * j * bs.length + 2 * j := by rw [Nat.mul_add, Nat.mul_one]
    have h4 : (bs.length + 1) * (bs.length + 1) = bs.length * bs.length + 2 * bs.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [h1, h3, h4]
    rw [h2] at hrec
    omega

theorem fromOddInc_props (k j : Nat) (l : List Nat)
    (hinc : l.Pairwise (· < ·)) (hodd : ∀ o ∈ l, o % 2 = 1) (hge : ∀ o ∈ l, o ≥ 2 * j + 3) :
    (fromOddInc k j l).Pairwise (· ≤ ·) ∧
    (∀ b ∈ fromOddInc k j l, b ≥ k + 1) := by
  induction l generalizing j with
  | nil => simp [fromOddInc]
  | cons o os ih =>
    rw [List.pairwise_cons] at hinc
    have ho_odd := hodd o (by simp)
    have ho_ge := hge o (by simp)
    have ⟨hpw, hlb⟩ := ih (j + 1) hinc.2 (fun x hx => hodd x (by simp [hx])) (fun x hx => by
      have hox := hinc.1 x hx; have hx_odd := hodd x (by simp [hx]); omega)
    refine ⟨?_, ?_⟩
    · simp only [fromOddInc, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro b hb
      cases os with
      | nil => simp [fromOddInc] at hb
      | cons o2 os' =>
        simp only [fromOddInc, List.mem_cons] at hb
        have ho12 := hinc.1 o2 (by simp)
        have ho2_odd := hodd o2 (by simp)
        rcases hb with rfl | hb
        · omega
        · simp only [fromOddInc, List.pairwise_cons] at hpw
          have := hpw.1 b hb; omega
    · intro b hb
      simp only [fromOddInc, List.mem_cons] at hb
      rcases hb with rfl | hb
      · omega
      · exact hlb b hb

theorem fromOddInc_head (k j : Nat) (o : Nat) (os : List Nat) :
    (fromOddInc k j (o :: os))[0]?.getD 0 = (o - 1) / 2 + k - j := rfl

theorem fromOddInc_last (k j : Nat) (l : List Nat) (hl : l ≠ []) :
    (fromOddInc k j l)[l.length - 1]?.getD 0 =
    (l[l.length - 1]?.getD 0 - 1) / 2 + k - (j + l.length - 1) := by
  induction l generalizing j with
  | nil => exact absurd rfl hl
  | cons o os ih =>
    cases os with
    | nil => simp [fromOddInc]
    | cons o2 os' =>
      have hne : o2 :: os' ≠ [] := by simp
      have hrec := ih (j + 1) hne
      simp only [List.length_cons, Nat.add_sub_cancel] at hrec ⊢
      change (((o - 1) / 2 + k - j) :: fromOddInc k (j + 1) (o2 :: os'))[os'.length + 1]?.getD 0 = _
      simp only [List.getElem?_cons_succ]
      rw [hrec]
      congr 1; omega

/-- Forward map `(π, k) ↦ λ ∈ Q_od^{eu,(A)}(2m)`. -/
def decodeA1 (π : List Nat) (k : Nat) : List Nat :=
  let E := ((π.drop (2 * k)).reverse).map (· * 2)
  let O := (toOddInc k 0 (π.take (2 * k))).reverse
  E ++ O

/-- Inverse map `λ ∈ Q_od^{eu,(A)}(2m) ↦ (π, k)`. -/
def encodeA1 (l : List Nat) : List Nat × Nat :=
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  let k := O.length / 2
  let B := fromOddInc k 0 O.reverse
  let μ := E.reverse.map (· / 2)
  (B ++ μ, k)

theorem sum_map_mul2 (l : List Nat) : (l.map (· * 2)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem decodeA1_mem (m : Nat) (π : List Nat) (hπ : π ∈ P_ge2_inc m) (k : Nat) (hk : k ∈ Vlist π) :
    decodeA1 π k ∈ Q_od_eu_A_list (2 * m) := by
  rw [mem_P_ge2_inc] at hπ
  rw [mem_Vlist] at hk
  obtain ⟨hinc, hge2, hsum⟩ := hπ
  obtain ⟨hk1, h2k_le, hz0, hgap⟩ := hk
  have hsplit := List.take_append_drop (2 * k) π
  have hpw := hinc; rw [← hsplit, List.pairwise_append] at hpw
  obtain ⟨hBinc, hμinc, hBμ⟩ := hpw
  have hBlen : (π.take (2 * k)).length = 2 * k := by simp; omega
  have hBge : ∀ b ∈ π.take (2 * k), b + 0 ≥ k + 1 := by
    intro b hb
    cases hπ0 : π with
    | nil => simp [hπ0] at h2k_le; omega
    | cons z0 zs =>
      rw [hπ0] at hz0 hinc
      simp at hz0
      have hb_mem : b ∈ z0 :: zs := hπ0 ▸ List.mem_of_mem_take hb
      simp only [List.mem_cons] at hb_mem
      rcases hb_mem with rfl | hb_mem
      · omega
      · have := (List.pairwise_cons.1 hinc).1 b hb_mem; omega
  have ⟨hOinc, hOprops⟩ := toOddInc_props k 0 (π.take (2 * k)) hBinc hBge
  let E := ((π.drop (2 * k)).reverse).map (· * 2)
  let O := (toOddInc k 0 (π.take (2 * k))).reverse
  have hEdec : E.Pairwise (· ≥ ·) := by
    simp only [E, List.pairwise_map, List.pairwise_reverse]
    exact hμinc.imp (fun h => by omega)
  have hOdist : O.Pairwise (· > ·) := by
    simp only [O, List.pairwise_reverse]
    exact hOinc.imp (fun h => h)
  have hEev : ∀ x ∈ E, x % 2 = 0 ∧ x ≥ 4 := by
    intro x hx; simp only [E, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hge2 y (List.mem_of_mem_drop hy); omega
  have hOodd : ∀ x ∈ O, x % 2 = 1 ∧ x ≥ 3 := by
    intro x hx; simp only [O, List.mem_reverse] at hx
    exact hOprops x hx
  have hEO : ∀ e ∈ E, ∀ o ∈ O, e > o := by
    intro e he o ho
    simp only [E, List.mem_map, List.mem_reverse] at he
    obtain ⟨y, hy, rfl⟩ := he
    simp only [O, List.mem_reverse] at ho
    rcases hgap with hEq | hge_gap
    · have hdrop_nil : π.drop (2 * k) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop_nil] at hy; simp at hy
    · -- y ≥ π[2*k] ≥ π[2*k - 1] + k, and every b ∈ π.take (2*k) satisfies b ≤ π[2*k - 1]
      have hb_le : ∀ b ∈ π.take (2 * k), b ≤ π[2 * k - 1]?.getD 0 := by
        intro b hb
        have ⟨i, hi, hbi⟩ := List.mem_iff_getElem.1 hb
        have hlt : i < 2 * k := by omega
        have hi_eq : (π.take (2 * k))[i] = π[i]'(by omega) := List.getElem_take
        rw [hi_eq] at hbi
        have hlast_lt : 2 * k - 1 < π.length := by omega
        rw [List.getElem?_eq_getElem hlast_lt, Option.getD_some]
        by_cases hEq : i = 2 * k - 1
        · subst hEq; omega
        · have := List.pairwise_iff_getElem.1 hinc i (2 * k - 1) (by omega) hlast_lt (by omega)
          omega
      have hy_ge : π[2 * k]?.getD 0 ≤ y := by
        have ⟨j, hj, hyj⟩ := List.mem_iff_getElem.1 hy
        have hlt : 2 * k + j < π.length := by simp at hj; omega
        have hj_eq : (π.drop (2 * k))[j] = π[2 * k + j]'hlt := List.getElem_drop
        rw [hj_eq] at hyj
        have h2k_lt : 2 * k < π.length := by omega
        rw [List.getElem?_eq_getElem h2k_lt, Option.getD_some]
        by_cases hj0 : j = 0
        · subst hj0; simp at hyj; omega
        · have := List.pairwise_iff_getElem.1 hinc (2 * k) (2 * k + j) h2k_lt hlt (by omega)
          omega
      have ho_ub := toOddInc_ub k 0 (π.take (2 * k)) (π[2 * k - 1]?.getD 0) hb_le o ho
      rw [hBlen] at ho_ub
      omega
  have hOsum : O.sum = 2 * (π.take (2 * k)).sum := by
    simp only [O, List.sum_reverse]
    have hs := sum_toOddInc k 0 (π.take (2 * k)) hBge
    rw [hBlen] at hs
    have hsq : 2 * k * (2 * k) = (2 * k) * (2 * k) := rfl
    omega
  have hEsum : E.sum = 2 * (π.drop (2 * k)).sum := by
    simp only [E, sum_map_mul2, List.sum_reverse]
  have htot_sum : (E ++ O).sum = 2 * m := by
    have hps : π.sum = (π.take (2 * k)).sum + (π.drop (2 * k)).sum := by
      conv => lhs; rw [← hsplit]; rw [List.sum_append]
    rw [List.sum_append, hEsum, hOsum]; omega
  have hfiltO : (E ++ O).filter (fun x => x % 2 == 1) = O := by
    rw [List.filter_append]
    have h1 : E.filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; have := (hEev x hx).1; simp; omega
    have h2 : O.filter (fun x => x % 2 == 1) = O := by
      rw [List.filter_eq_self]; intro x hx; simp [(hOodd x hx).1]
    rw [h1, h2, List.nil_append]
  have hex_odd : ∃ o ∈ E ++ O, o % 2 = 1 := by
    have hOlen : O.length = 2 * k := by simp [O, length_toOddInc, hBlen]
    cases h : O with
    | nil => rw [h] at hOlen; simp at hOlen; omega
    | cons a t => exact ⟨a, by simp, (hOodd a (by simp [h])).1⟩
  rw [mem_Q_od_eu_A_list]
  change IsQ_od_eu_A (2 * m) (E ++ O)
  refine ⟨⟨?_, ?_, htot_sum⟩, ?_, ?_, ?_, hex_odd⟩
  · rw [List.pairwise_append]
    exact ⟨hEdec, hOdist.imp (fun h => by omega), fun e he o ho => by have := hEO e he o ho; omega⟩
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · have := (hEev x h).2; omega
    · have := (hOodd x h).2; omega
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · have := (hEev x h).2; omega
    · have := (hOodd x h).2; omega
  · rw [hfiltO]; exact hOdist
  · intro e he hep o ho hop
    rw [List.mem_append] at he ho
    rcases he with he | he
    · rcases ho with ho | ho
      · have := (hEev o ho).1; omega
      · exact hEO e he o ho
    · have := (hOodd e he).1; omega

theorem encodeA1_decodeA1 (m : Nat) (π : List Nat) (hπ : π ∈ P_ge2_inc m) (k : Nat) (hk : k ∈ Vlist π) :
    encodeA1 (decodeA1 π k) = (π, k) := by
  rw [mem_P_ge2_inc] at hπ
  rw [mem_Vlist] at hk
  obtain ⟨hinc, hge2, hsum⟩ := hπ
  obtain ⟨hk1, h2k_le, hz0, hgap⟩ := hk
  have hBlen : (π.take (2 * k)).length = 2 * k := by simp; omega
  have hBge : ∀ b ∈ π.take (2 * k), b + 0 ≥ k + 1 := by
    intro b hb
    cases hπ0 : π with
    | nil => simp [hπ0] at h2k_le; omega
    | cons z0 zs =>
      rw [hπ0] at hz0 hinc; simp at hz0
      have hb_mem : b ∈ z0 :: zs := hπ0 ▸ List.mem_of_mem_take hb
      simp only [List.mem_cons] at hb_mem
      rcases hb_mem with rfl | hb_mem
      · omega
      · have := (List.pairwise_cons.1 hinc).1 b hb_mem; omega
  have hsplit := List.take_append_drop (2 * k) π
  have hBinc : (π.take (2 * k)).Pairwise (· ≤ ·) := by
    have := hinc; rw [← hsplit, List.pairwise_append] at this; exact this.1
  have hOprops := (toOddInc_props k 0 (π.take (2 * k)) hBinc hBge).2
  let E := ((π.drop (2 * k)).reverse).map (· * 2)
  let O := (toOddInc k 0 (π.take (2 * k))).reverse
  have hfiltE : (E ++ O).filter (fun x => x % 2 == 0) = E := by
    rw [List.filter_append]
    have h1 : E.filter (fun x => x % 2 == 0) = E := by
      rw [List.filter_eq_self]; intro x hx; simp only [E, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx; simp
    have h2 : O.filter (fun x => x % 2 == 0) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp only [O, List.mem_reverse] at hx
      have := (hOprops x hx).1; simp; omega
    rw [h1, h2, List.append_nil]
  have hfiltO : (E ++ O).filter (fun x => x % 2 == 1) = O := by
    rw [List.filter_append]
    have h1 : E.filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp only [E, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx; simp
    have h2 : O.filter (fun x => x % 2 == 1) = O := by
      rw [List.filter_eq_self]; intro x hx; simp only [O, List.mem_reverse] at hx
      simp [(hOprops x hx).1]
    rw [h1, h2, List.nil_append]
  have hOlen : O.length / 2 = k := by simp [O, length_toOddInc, hBlen]
  have hErev : E.reverse.map (· / 2) = π.drop (2 * k) := by
    simp only [E, List.map_reverse, List.reverse_reverse, List.map_map]
    have : ∀ (xs : List Nat), xs.map ((· / 2) ∘ (· * 2)) = xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons a t ih => simp [Function.comp, ih]
    exact this _
  change encodeA1 (E ++ O) = (π, k)
  unfold encodeA1
  simp only [hfiltE, hfiltO, hOlen, hErev]
  simp only [O, List.reverse_reverse, fromOddInc_toOddInc k 0 _ hBge, hsplit]

theorem sum_mod2_eq_count_odd (l : List Nat) :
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

theorem decodeA1_encodeA1 (m : Nat) (l : List Nat) (hl : l ∈ Q_od_eu_A_list (2 * m)) :
    let p := encodeA1 l
    p.1 ∈ P_ge2_inc m ∧ p.2 ∈ Vlist p.1 ∧ decodeA1 p.1 p.2 = l := by
  rw [mem_Q_od_eu_A_list] at hl
  obtain ⟨⟨hdec, hge1, hsum⟩, hge2, hOdist, hsep, ⟨o0, ho0, ho0p⟩⟩ := hl
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  have hsplit : l = E ++ O := split_parity_append l 0 hdec
    (fun a ha hpa b hb hpb => hsep a ha (by omega) b hb (by omega))
  have hOlen_ev : O.length % 2 = 0 := by
    have h1 := sum_mod2_eq_count_odd l
    rw [hsum] at h1
    change (l.filter (fun x => x % 2 == 1)).length % 2 = 0
    omega
  have hOlen_pos : 0 < O.length := by
    have hmem : o0 ∈ O := List.mem_filter.2 ⟨ho0, by simp [ho0p]⟩
    cases h : O with
    | nil => rw [h] at hmem; simp at hmem
    | cons _ _ => simp
  let k := O.length / 2
  have hk1 : 1 ≤ k := by omega
  have hOlen_eq : O.length = 2 * k := by omega
  have hOrev_inc : O.reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]; exact hOdist.imp (fun h => h)
  have hOodd : ∀ o ∈ O.reverse, o % 2 = 1 := fun o ho => by
    have := List.mem_reverse.1 ho
    simp only [O, List.mem_filter, beq_iff_eq] at this; exact this.2
  have hOge3 : ∀ o ∈ O.reverse, o ≥ 3 := fun o ho => by
    have h1 := List.mem_reverse.1 ho
    have h2 := hge2 o (List.mem_filter.1 h1).1
    have h3 := hOodd o ho; omega
  have ⟨hBinc, hBge⟩ := fromOddInc_props k 0 O.reverse hOrev_inc hOodd hOge3
  let B := fromOddInc k 0 O.reverse
  let μ := E.reverse.map (· / 2)
  have hBlen : B.length = 2 * k := by simp [B, length_fromOddInc, hOlen_eq]
  have hEdec : E.Pairwise (· ≥ ·) := hdec.filter _
  have hEev : ∀ e ∈ E, e % 2 = 0 := fun e he => by
    simp only [E, List.mem_filter, beq_iff_eq] at he; exact he.2
  have hμinc : μ.Pairwise (· ≤ ·) := by
    simp only [μ, List.pairwise_map, List.pairwise_reverse]
    exact hEdec.imp (fun h => by omega)
  have hμge2 : ∀ x ∈ μ, x ≥ 2 := by
    intro x hx; simp only [μ, List.mem_map, List.mem_reverse] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have h1 := hge2 e (List.mem_filter.1 he).1
    have h2 := hEev e he
    have h3 := hsep e (List.mem_filter.1 he).1 h2 o0 ho0 ho0p
    have h4 := hge2 o0 ho0
    omega
  -- Every b ∈ B and y ∈ μ satisfy b + k ≤ y!
  have hBμ_gap : ∀ b ∈ B, ∀ y ∈ μ, b + k ≤ y := by
    intro b hb y hy
    simp only [μ, List.mem_map, List.mem_reverse] at hy
    obtain ⟨e, he, rfl⟩ := hy
    -- b ≤ B[2k-1] = (O.reverse[2k-1] - 1)/2 + k - (2k - 1) = (o_max - 1)/2 - k + 1
    have hOrev_len : O.reverse.length = 2 * k := by rw [List.length_reverse, hOlen_eq]
    have hOne : O.reverse ≠ [] := by intro h; rw [h] at hOrev_len; simp at hOrev_len; omega
    have hBlast := fromOddInc_last k 0 O.reverse hOne
    rw [hOrev_len] at hBlast
    have hOmax_mem : O.reverse[2 * k - 1]?.getD 0 ∈ O := by
      have hlt : 2 * k - 1 < O.reverse.length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.mem_reverse.1 (List.getElem_mem hlt)
    have hgt : e > O.reverse[2 * k - 1]?.getD 0 :=
      hsep e (List.mem_filter.1 he).1 (hEev e he) _ (List.mem_filter.1 hOmax_mem).1
        (hOodd _ (List.mem_reverse.2 hOmax_mem))
    have hOmax_odd := hOodd _ (List.mem_reverse.2 hOmax_mem)
    have hOmax_ge : O.reverse[2 * k - 1]?.getD 0 ≥ 2 * (2 * k - 1) + 3 := by
      have hge_all : ∀ (xs : List Nat) (c : Nat), xs.Pairwise (· < ·) →
          (∀ x ∈ xs, x % 2 = 1) → (∀ x ∈ xs, x ≥ c) →
          ∀ (i : Nat), i < xs.length → xs[i]?.getD 0 ≥ 2 * i + c := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ i hi; simp at hi
        | cons x xs ih =>
          intro c hpw ho hc i hi
          rw [List.pairwise_cons] at hpw
          cases i with
          | zero => simp; exact hc x (by simp)
          | succ i' =>
            simp only [List.getElem?_cons_succ]
            have hrec := ih (c + 2) hpw.2 (fun y hy => ho y (by simp [hy])) (fun y hy => by
              have hxy := hpw.1 y hy; have hxo := ho x (by simp); have hyo := ho y (by simp [hy])
              have hxc := hc x (by simp); omega) i' (by simp at hi; omega)
            omega
      exact hge_all O.reverse 3 hOrev_inc hOodd hOge3 (2 * k - 1) (by omega)
    have he_ev := hEev e he
    have hb_le : b ≤ B[2 * k - 1]?.getD 0 := by
      have hBinc' : B.Pairwise (· ≤ ·) := hBinc
      have ⟨i, hi, hbi⟩ := List.mem_iff_getElem.1 hb
      have hlast : 2 * k - 1 < B.length := by omega
      rw [List.getElem?_eq_getElem hlast, Option.getD_some]
      by_cases hEq : i = 2 * k - 1
      · subst hEq; omega
      · have := List.pairwise_iff_getElem.1 hBinc' i (2 * k - 1) hi hlast (by omega)
        omega
    change b ≤ (fromOddInc k 0 O.reverse)[2 * k - 1]?.getD 0 at hb_le
    rw [hBlast] at hb_le
    omega
  have hπinc : (B ++ μ).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    exact ⟨hBinc, hμinc, fun b hb y hy => by have := hBμ_gap b hb y hy; omega⟩
  have hπge2 : ∀ x ∈ B ++ μ, x ≥ 2 := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · have := hBge x h; omega
    · exact hμge2 x h
  have htoO : toOddInc k 0 B = O.reverse :=
    toOddInc_fromOddInc k 0 O.reverse hOrev_inc hOodd hOge3
  have hOsum : 2 * B.sum = O.sum := by
    have hs := sum_toOddInc k 0 B (fun b hb => by have := hBge b hb; omega)
    rw [htoO, List.sum_reverse, hBlen] at hs
    have hsq : 2 * k * (2 * k) = (2 * k) * (2 * k) := rfl
    omega
  have hEsum : 2 * μ.sum = E.sum := by
    have hmul : μ.map (· * 2) = E.reverse := by
      simp only [μ, List.map_map]
      have : ∀ (xs : List Nat), (∀ e ∈ xs, e % 2 = 0) → xs.map ((· * 2) ∘ (· / 2)) = xs := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, Function.comp]
          rw [ih (fun x hx => hxs x (by simp [hx]))]
          have := hxs a (by simp); congr 1; omega
      exact this E.reverse (fun e he => hEev e (List.mem_reverse.1 he))
    have := sum_map_mul2 μ
    rw [hmul, List.sum_reverse] at this; exact this.symm
  have hπsum : (B ++ μ).sum = m := by
    have hls : l.sum = E.sum + O.sum := by conv => lhs; rw [hsplit]; rw [List.sum_append]
    rw [List.sum_append]; omega
  -- Check k ∈ Vlist (B ++ μ)
  have hk_mem : k ∈ Vlist (B ++ μ) := by
    rw [mem_Vlist]
    refine ⟨hk1, by simp [hBlen], ?_, ?_⟩
    · have h0lt : 0 < B.length := by omega
      rw [List.getElem?_append_left h0lt, List.getElem?_eq_getElem h0lt, Option.getD_some]
      exact hBge _ (List.getElem_mem h0lt)
    · cases hμ0 : μ with
      | nil => left; simp [hBlen]
      | cons y0 ys =>
        right
        have hlt1 : 2 * k - 1 < B.length := by omega
        rw [List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some]
        rw [List.getElem?_append_right (by omega)]
        simp [hBlen]
        exact hBμ_gap _ (List.getElem_mem hlt1) y0 (by simp [hμ0])
  -- Check decodeA1 (B ++ μ) k = l
  have hdec_eq : decodeA1 (B ++ μ) k = l := by
    unfold decodeA1
    rw [List.take_left' hBlen, List.drop_left' hBlen, htoO, List.reverse_reverse]
    have hErec : μ.reverse.map (· * 2) = E := by
      simp only [μ, List.map_reverse, List.reverse_reverse, List.map_map]
      have : ∀ (xs : List Nat), (∀ e ∈ xs, e % 2 = 0) → xs.map ((· * 2) ∘ (· / 2)) = xs := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, Function.comp]
          rw [ih (fun x hx => hxs x (by simp [hx]))]
          have := hxs a (by simp); congr 1; omega
      exact this E hEev
    rw [hErec, ← hsplit]
  exact ⟨mem_P_ge2_inc.2 ⟨hπinc, hπge2, hπsum⟩, hk_mem, hdec_eq⟩

/-- **Lemma A1**: `q_od^{eu,(A)}(2m) = ∑_{π ∈ P_ge2_inc m} |V(π)|`. -/
theorem q_od_eq_sum_V (m : Nat) :
    (Q_od_eu_A_list (2 * m)).length = ((P_ge2_inc m).map vCount).sum := by
  let L := (P_ge2_inc m).flatMap (fun π => (Vlist π).map (decodeA1 π))
  have hL_len : L.length = ((P_ge2_inc m).map vCount).sum := by
    simp only [L, length_flatMap, List.length_map]; rfl
  rw [← hL_len]
  have hL_nodup : L.Nodup := by
    apply nodup_flatMap_of (nodup_P_ge2_inc m)
    · intro π hπ
      apply nodup_map_of_injOn (nodup_Vlist π)
      intro k₁ hk₁ k₂ hk₂ heq
      have := congrArg (fun x => (encodeA1 x).2) heq
      simp only [encodeA1_decodeA1 m π hπ k₁ hk₁, encodeA1_decodeA1 m π hπ k₂ hk₂] at this
      exact this
    · intro π₁ hπ₁ π₂ hπ₂ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨k₁, hk₁, rfl⟩ := hx₁
      obtain ⟨k₂, hk₂, heq⟩ := hx₂
      have := congrArg (fun y => (encodeA1 y).1) heq
      simp only [encodeA1_decodeA1 m π₁ hπ₁ k₁ hk₁, encodeA1_decodeA1 m π₂ hπ₂ k₂ hk₂] at this
      exact hne this.symm
  apply length_eq_of_mem_iff (nodup_Q_od_eu_A_list (2 * m)) hL_nodup
  intro l
  simp only [L, List.mem_flatMap, List.mem_map]
  constructor
  · intro hl
    have ⟨h1, h2, h3⟩ := decodeA1_encodeA1 m l hl
    exact ⟨(encodeA1 l).1, h1, (encodeA1 l).2, h2, h3⟩
  · rintro ⟨π, hπ, k, hk, rfl⟩
    exact decodeA1_mem m π hπ k hk

/-! ## Lemma A2: Retraction `R : P(m) \ {(1^m)} → P_ge2_inc m` with fibre size `(z₁ - 1) * δ(π)` -/

/-- Sorted deduplication of a weakly increasing list. -/
def dedupSorted : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: t => if x = y then dedupSorted (y :: t) else x :: dedupSorted (y :: t)

def distinctCount (l : List Nat) : Nat := (dedupSorted l).length

theorem mem_dedupSorted {l : List Nat} {x : Nat} : x ∈ dedupSorted l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a t ih =>
    cases t with
    | nil => simp [dedupSorted]
    | cons b t' =>
      simp only [dedupSorted]
      split
      · rename_i heq; subst heq; rw [ih]; simp
      · simp only [List.mem_cons, ih]

theorem nodup_dedupSorted (l : List Nat) (hinc : l.Pairwise (· ≤ ·)) :
    (dedupSorted l).Nodup := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a t ih =>
    cases t with
    | nil => simp [dedupSorted]
    | cons b t' =>
      rw [List.pairwise_cons] at hinc
      simp only [dedupSorted]
      split
      · exact ih hinc.2
      · rename_i hne
        rw [List.nodup_cons]
        refine ⟨?_, ih hinc.2⟩
        rw [mem_dedupSorted]
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hne rfl
        · have hab : a ≤ b := hinc.1 b (by simp)
          have hba : b ≤ a := (List.pairwise_cons.1 hinc.2).1 a hmem
          exact hne (by omega)

/-- Insert `v` into a weakly increasing list preserving order. -/
def insertSorted (v : Nat) : List Nat → List Nat
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertSorted v xs

theorem insertSorted_erase_eq (l : List Nat) (hinc : l.Pairwise (· ≤ ·)) (x : Nat) (hx : x ∈ l) :
    insertSorted x (l.erase x) = l := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hinc
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      cases t with
      | nil => rfl
      | cons b t' =>
        simp only [insertSorted]
        have := hinc.1 b (by simp)
        rw [ite_eq_left this]
    · have hbeq : (a == x) = false := by simp [hax]
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false]
      have hxt : x ∈ t := by
        simp only [List.mem_cons] at hx; rcases hx with rfl | h; exact absurd rfl hax; exact h
      have hax_lt : a < x := by have := hinc.1 x hxt; omega
      simp only [insertSorted, ite_eq_right (by omega : ¬(x ≤ a))]
      rw [ih hinc.2 hxt]

theorem insertSorted_props (v : Nat) (l : List Nat) (hinc : l.Pairwise (· ≤ ·)) :
    (insertSorted v l).Pairwise (· ≤ ·) ∧
    (insertSorted v l).sum = v + l.sum ∧
    (∀ y ∈ insertSorted v l, y = v ∨ y ∈ l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a t ih =>
    rw [List.pairwise_cons] at hinc
    have ⟨hpw, hsum, hmem⟩ := ih hinc.2
    simp only [insertSorted]
    split
    · rename_i hva
      refine ⟨List.pairwise_cons.2 ⟨fun y hy => by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hva
        · have := hinc.1 y hy; omega, List.pairwise_cons.2 hinc⟩, by simp, ?_⟩
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (by simp)
      · exact Or.inr (by simp [hy])
    · rename_i hnot
      refine ⟨List.pairwise_cons.2 ⟨fun y hy => by
        rcases hmem y hy with rfl | hy
        · omega
        · exact hinc.1 y hy, hpw⟩, by simp [hsum]; omega, ?_⟩
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Or.inr (by simp)
      · rcases hmem y hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (by simp [hy])

/-- Fibre elements of `π ∈ P_ge2_inc m` under retraction `R`, as weakly decreasing partitions of `m`. -/
def fibreA2 (π : List Nat) : List (List Nat) :=
  let z1 := π.headD 0
  (dedupSorted π).flatMap (fun x =>
    (List.range (z1 - 1)).map (fun j =>
      let c := x - z1 + j
      (List.replicate c 1 ++ (x - c) :: (π.erase x)).reverse))

/-- Retraction `R` on a partition `l ∈ allPartitions m` (not `[1^m]`): returns `(π, x, j)`. -/
def retractA2 (l : List Nat) : List Nat × Nat × Nat :=
  let σ := l.reverse
  let c := (σ.filter (fun y => y == 1)).length
  let rest := σ.filter (fun y => y != 1)
  match rest with
  | [] => ([], 0, 0)
  | a :: t =>
    let π := insertSorted (a + c) t
    let z1 := π.headD 0
    (π, a + c, c - (a + c - z1))

theorem length_fibreA2 (π : List Nat) :
    (fibreA2 π).length = (π.headD 0 - 1) * distinctCount π := by
  unfold fibreA2 distinctCount
  rw [length_flatMap]
  have : ∀ (xs : List Nat) (k : Nat), (xs.map (fun _ => k)).sum = k * xs.length := by
    intro xs k; induction xs with
    | nil => simp
    | cons a t ih => simp [ih, Nat.mul_add]; omega
  simp only [List.length_map, List.length_range]
  exact this (dedupSorted π) (π.headD 0 - 1)

theorem pairwise_erase {l : List Nat} {r : Nat → Nat → Prop} (h : l.Pairwise r) (x : Nat) :
    (l.erase x).Pairwise r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    by_cases hax : a = x
    · subst hax; simp [h.2]
    · have hbeq : (a == x) = false := by simp [hax]
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.pairwise_cons]
      exact ⟨fun y hy => h.1 y (List.mem_of_mem_erase hy), ih h.2⟩

theorem sum_perm_eq {l₁ l₂ : List Nat} (hp : List.Perm l₁ l₂) : l₁.sum = l₂.sum := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b _ => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_erase_mem {l : List Nat} {x : Nat} (hx : x ∈ l) : (l.erase x).sum + x = l.sum := by
  have hs := sum_perm_eq (List.perm_cons_erase hx)
  simp at hs; omega

theorem sum_replicate_one (c : Nat) : (List.replicate c 1).sum = c := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.replicate_succ, ih]; omega

theorem fibreA2_mem (m : Nat) (π : List Nat) (hπ : π ∈ P_ge2_inc m)
    (l : List Nat) (hl : l ∈ fibreA2 π) :
    l ∈ allPartitions m ∧ l ≠ List.replicate m 1 := by
  rw [mem_P_ge2_inc] at hπ
  obtain ⟨hinc, hge2, hsum⟩ := hπ
  unfold fibreA2 at hl
  rw [List.mem_flatMap] at hl
  obtain ⟨x, hx_dedup, hl⟩ := hl
  rw [mem_dedupSorted] at hx_dedup
  rw [List.mem_map] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  rw [List.mem_range] at hj
  let z1 := π.headD 0
  have hz1_le : ∀ y ∈ π, z1 ≤ y := by
    cases hπ0 : π with
    | nil => simp
    | cons a t =>
      simp only [z1, hπ0, List.headD_cons]
      rw [hπ0, List.pairwise_cons] at hinc
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Nat.le_refl _
      · exact hinc.1 y hy
  have hz1_ge2 : z1 ≥ 2 := by
    cases hπ0 : π with
    | nil => rw [hπ0] at hx_dedup; simp at hx_dedup
    | cons a t => simp only [z1, hπ0, List.headD_cons]; exact hge2 a (by simp [hπ0])
  have hx_ge : z1 ≤ x := hz1_le x hx_dedup
  let c := x - z1 + j
  have hxc_ge2 : x - c ≥ 2 := by omega
  have hxc_le : x - c ≤ z1 := by omega
  have hinc_body : ((x - c) :: π.erase x).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun y hy => by have := hz1_le y (List.mem_of_mem_erase hy); omega, pairwise_erase hinc x⟩
  have hinc_full : (List.replicate c 1 ++ (x - c) :: π.erase x).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨by
      clear hinc_body; induction c with
      | zero => simp
      | succ c ih => rw [List.replicate_succ, List.pairwise_cons]; exact ⟨fun y hy => by rw [List.mem_replicate] at hy; omega, ih⟩,
      hinc_body, fun a ha b hb => by
        rw [List.mem_replicate] at ha
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · omega
        · have := hge2 b (List.mem_of_mem_erase hb); omega⟩
  have hge1 : ∀ y ∈ (List.replicate c 1 ++ (x - c) :: π.erase x).reverse, y ≥ 1 := by
    intro y hy; rw [List.mem_reverse, List.mem_append] at hy
    rcases hy with h | h
    · rw [List.mem_replicate] at h; omega
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := hge2 y (List.mem_of_mem_erase h); omega
  have htot_sum : (List.replicate c 1 ++ (x - c) :: π.erase x).reverse.sum = m := by
    rw [List.sum_reverse, List.sum_append, sum_replicate_one, List.sum_cons]
    have := sum_erase_mem hx_dedup; omega
  refine ⟨(mem_allPartitions m _).2 ⟨by rw [List.pairwise_reverse]; exact hinc_full.imp (fun h => h), hge1, htot_sum⟩, ?_⟩
  intro heq
  have hmem : x - c ∈ (List.replicate c 1 ++ (x - c) :: π.erase x).reverse := by simp
  rw [heq, List.mem_replicate] at hmem
  omega

theorem retractA2_fibreA2 (m : Nat) (π : List Nat) (hπ : π ∈ P_ge2_inc m)
    (x : Nat) (hx : x ∈ dedupSorted π) (j : Nat) (hj : j < π.headD 0 - 1) :
    let z1 := π.headD 0
    let c := x - z1 + j
    retractA2 (List.replicate c 1 ++ (x - c) :: (π.erase x)).reverse = (π, x, j) := by
  rw [mem_P_ge2_inc] at hπ
  obtain ⟨hinc, hge2, hsum⟩ := hπ
  rw [mem_dedupSorted] at hx
  let z1 := π.headD 0
  have hz1_le : ∀ y ∈ π, z1 ≤ y := by
    cases hπ0 : π with
    | nil => simp
    | cons a t =>
      simp only [z1, hπ0, List.headD_cons]
      rw [hπ0, List.pairwise_cons] at hinc
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy; exact Nat.le_refl _; exact hinc.1 y hy
  have hz1_ge2 : z1 ≥ 2 := by
    cases hπ0 : π with
    | nil => rw [hπ0] at hx; simp at hx
    | cons a t => simp only [z1, hπ0, List.headD_cons]; exact hge2 a (by simp [hπ0])
  have hx_ge : z1 ≤ x := hz1_le x hx
  let c := x - z1 + j
  have hxc_ge2 : x - c ≥ 2 := by omega
  have hfilt1 : (List.replicate c 1 ++ (x - c) :: π.erase x).filter (fun y => y == 1) = List.replicate c 1 := by
    rw [List.filter_append]
    have h1 : (List.replicate c 1).filter (fun y => y == 1) = List.replicate c 1 := by
      rw [List.filter_eq_self]; intro y hy; rw [List.mem_replicate] at hy; simp [hy.2]
    have h2 : ((x - c) :: π.erase x).filter (fun y => y == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp; omega
      · have := hge2 y (List.mem_of_mem_erase hy); simp; omega
    rw [h1, h2, List.append_nil]
  have hfilt2 : (List.replicate c 1 ++ (x - c) :: π.erase x).filter (fun y => y != 1) = (x - c) :: π.erase x := by
    rw [List.filter_append]
    have h1 : (List.replicate c 1).filter (fun y => y != 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy; rw [List.mem_replicate] at hy; simp [hy.2]
    have h2 : ((x - c) :: π.erase x).filter (fun y => y != 1) = (x - c) :: π.erase x := by
      rw [List.filter_eq_self]; intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp; omega
      · have := hge2 y (List.mem_of_mem_erase hy); simp; omega
    rw [h1, h2, List.nil_append]
  change retractA2 (List.replicate c 1 ++ (x - c) :: π.erase x).reverse = (π, x, j)
  unfold retractA2
  simp only [List.reverse_reverse, hfilt1, hfilt2, List.length_replicate]
  have hadd : x - c + c = x := by omega
  rw [hadd, insertSorted_erase_eq π hinc x hx]
  congr 2; simp only [c, z1]; omega

theorem split_ones_ge2 (σ : List Nat) (hinc : σ.Pairwise (· ≤ ·)) (hge1 : ∀ y ∈ σ, y ≥ 1) :
    σ = List.replicate (σ.filter (fun y => y == 1)).length 1 ++ σ.filter (fun y => y != 1) := by
  induction σ with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hinc
    have iht := ih hinc.2 (fun y hy => hge1 y (by simp [hy]))
    have ha1 := hge1 a (by simp)
    simp only [List.filter_cons]
    by_cases ha : a = 1
    · subst ha
      simp only [beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.length_cons, List.replicate_succ, List.cons_append]
      exact congrArg (1 :: ·) iht
    · have h1 : (a == 1) = false := by simp [ha]
      have h2 : (a != 1) = true := by simp [ha]
      simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]
      -- Every element of t is ≥ a ≥ 2, so t.filter (· == 1) = []
      have ht1 : t.filter (fun y => y == 1) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; have := hinc.1 y hy; simp; omega
      rw [ht1] at iht ⊢
      simp only [List.length_nil, List.replicate_zero, List.nil_append] at iht ⊢
      exact congrArg (a :: ·) iht

theorem pairwise_replicate_one (m : Nat) : (List.replicate m 1).Pairwise (· ≥ ·) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun y hy => by rw [List.mem_replicate] at hy; omega, ih⟩

/-- **Lemma A2**: For `m ≥ 2`,
`p(m) = 1 + ∑_{π ∈ P_ge2_inc m} (z₁(π) - 1) * δ(π)`. -/
theorem p_eq_one_add_sum_fibre (m : Nat) (_hm : m ≥ 2) :
    (allPartitions m).length =
    1 + ((P_ge2_inc m).map (fun π => (π.headD 0 - 1) * distinctCount π)).sum := by
  let L := List.replicate m 1 :: (P_ge2_inc m).flatMap fibreA2
  have hL_len : L.length = 1 + ((P_ge2_inc m).map (fun π => (π.headD 0 - 1) * distinctCount π)).sum := by
    simp only [L, List.length_cons, length_flatMap, length_fibreA2]; omega
  rw [← hL_len]
  have hflat_nodup : ((P_ge2_inc m).flatMap fibreA2).Nodup := by
    apply nodup_flatMap_of (nodup_P_ge2_inc m)
    · intro π hπ
      have hinc := (mem_P_ge2_inc.1 hπ).1
      unfold fibreA2
      apply nodup_flatMap_of (nodup_dedupSorted π hinc)
      · intro x hx
        apply nodup_map_of_injOn List.nodup_range
        intro j₁ hj₁ j₂ hj₂ heq
        rw [List.mem_range] at hj₁ hj₂
        have := congrArg (fun l => (retractA2 l).2.2) heq
        simp only [retractA2_fibreA2 m π hπ x hx j₁ hj₁, retractA2_fibreA2 m π hπ x hx j₂ hj₂] at this
        exact this
      · intro x₁ hx₁ x₂ hx₂ hne l hl₁ hl₂
        rw [List.mem_map] at hl₁ hl₂
        obtain ⟨j₁, hj₁, rfl⟩ := hl₁
        obtain ⟨j₂, hj₂, heq⟩ := hl₂
        rw [List.mem_range] at hj₁ hj₂
        have := congrArg (fun l => (retractA2 l).2.1) heq
        simp only [retractA2_fibreA2 m π hπ x₁ hx₁ j₁ hj₁, retractA2_fibreA2 m π hπ x₂ hx₂ j₂ hj₂] at this
        exact hne this.symm
    · intro π₁ hπ₁ π₂ hπ₂ hne l hl₁ hl₂
      unfold fibreA2 at hl₁ hl₂
      rw [List.mem_flatMap] at hl₁ hl₂
      obtain ⟨x₁, hx₁, hl₁⟩ := hl₁
      obtain ⟨x₂, hx₂, hl₂⟩ := hl₂
      rw [List.mem_map] at hl₁ hl₂
      obtain ⟨j₁, hj₁, rfl⟩ := hl₁
      obtain ⟨j₂, hj₂, heq⟩ := hl₂
      rw [List.mem_range] at hj₁ hj₂
      have := congrArg (fun l => (retractA2 l).1) heq
      simp only [retractA2_fibreA2 m π₁ hπ₁ x₁ hx₁ j₁ hj₁, retractA2_fibreA2 m π₂ hπ₂ x₂ hx₂ j₂ hj₂] at this
      exact hne this.symm
  have hL_nodup : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hflat_nodup⟩
    rw [List.mem_flatMap]
    rintro ⟨π, hπ, hmem⟩
    exact (fibreA2_mem m π hπ _ hmem).2 rfl
  apply length_eq_of_mem_iff (nodup_allPartitions m) hL_nodup
  intro l
  simp only [L, List.mem_cons, List.mem_flatMap]
  constructor
  · intro hl
    by_cases hones : l = List.replicate m 1
    · exact Or.inl hones
    · right
      rw [mem_allPartitions] at hl
      obtain ⟨hdec, hge1, hsum⟩ := hl
      let σ := l.reverse
      have hσ_inc : σ.Pairwise (· ≤ ·) := by rw [List.pairwise_reverse]; exact hdec.imp (fun h => h)
      have hσ_ge1 : ∀ y ∈ σ, y ≥ 1 := fun y hy => hge1 y (List.mem_reverse.1 hy)
      have hσ_sum : σ.sum = m := by rw [List.sum_reverse, hsum]
      have hσ_split := split_ones_ge2 σ hσ_inc hσ_ge1
      let c := (σ.filter (fun y => y == 1)).length
      let rest := σ.filter (fun y => y != 1)
      have hσ_split' : σ = List.replicate c 1 ++ rest := hσ_split
      cases hrest : rest with
      | nil =>
        rw [hrest, List.append_nil] at hσ_split'
        have hc_eq : c = m := by
          have := congrArg List.sum hσ_split'
          rw [sum_replicate_one, hσ_sum] at this; exact this.symm
        rw [hc_eq] at hσ_split'
        have hl_eq : l = List.replicate m 1 := by
          have := congrArg List.reverse hσ_split'
          simp only [σ, List.reverse_reverse, List.reverse_replicate] at this
          exact this
        exact absurd hl_eq hones
      | cons a t =>
        have ha_mem : a ∈ rest := by simp [hrest]
        have ha_ge2 : a ≥ 2 := by
          simp only [rest, List.mem_filter, bne_iff_ne] at ha_mem
          have := hσ_ge1 a ha_mem.1; omega
        have ht_ge2 : ∀ y ∈ t, y ≥ 2 := by
          intro y hy
          have hmem : y ∈ rest := by simp [hrest, hy]
          simp only [rest, List.mem_filter, bne_iff_ne] at hmem
          have := hσ_ge1 y hmem.1; omega
        have hrest_inc : (a :: t).Pairwise (· ≤ ·) := by
          rw [← hrest]; exact hσ_inc.filter _
        rw [List.pairwise_cons] at hrest_inc
        let π := insertSorted (a + c) t
        have ⟨hπinc, hπsum_eq, hπmem⟩ := insertSorted_props (a + c) t hrest_inc.2
        have hπsum : π.sum = m := by
          have hs := congrArg List.sum hσ_split'
          rw [List.sum_append, sum_replicate_one, hrest, List.sum_cons, hσ_sum] at hs
          change (insertSorted (a + c) t).sum = m
          omega
        have hπge2 : ∀ y ∈ π, y ≥ 2 := by
          intro y hy; rcases hπmem y hy with rfl | hy
          · omega
          · exact ht_ge2 y hy
        have hπ_in : π ∈ P_ge2_inc m := mem_P_ge2_inc.2 ⟨hπinc, hπge2, hπsum⟩
        have hac_mem : a + c ∈ π := by
          have : ∀ (v : Nat) (xs : List Nat), v ∈ insertSorted v xs := by
            intro v xs; induction xs with
            | nil => simp [insertSorted]
            | cons b bs ih => simp only [insertSorted]; split <;> simp [ih]
          exact this (a + c) t
        let z1 := π.headD 0
        have ha_le_z1 : a ≤ z1 := by
          cases hπ0 : π with
          | nil => rw [hπ0] at hac_mem; simp at hac_mem
          | cons b bs =>
            simp only [z1, hπ0, List.headD_cons]
            have hb_mem : b ∈ insertSorted (a + c) t := by
              change b ∈ π; rw [hπ0]; simp
            rcases hπmem b hb_mem with rfl | hb
            · omega
            · exact hrest_inc.1 b hb
        have hz1_le_ac : z1 ≤ a + c := by
          cases hπ0 : π with
          | nil => rw [hπ0] at hac_mem; simp at hac_mem
          | cons b bs =>
            simp only [z1, hπ0, List.headD_cons]
            have hπinc' : (b :: bs).Pairwise (· ≤ ·) := hπ0 ▸ hπinc
            rw [hπ0] at hac_mem
            simp only [List.mem_cons] at hac_mem
            rcases hac_mem with rfl | hac_mem
            · exact Nat.le_refl _
            · exact (List.pairwise_cons.1 hπinc').1 (a + c) hac_mem
        have herase : π.erase (a + c) = t := by
          have : ∀ (v : Nat) (xs : List Nat), (insertSorted v xs).erase v = xs := by
            intro v xs; induction xs with
            | nil => simp [insertSorted]
            | cons b bs ih =>
              simp only [insertSorted]
              split
              · simp
              · rename_i hnot
                have hne : (b == v) = false := by simp; omega
                simp [hne, ih]
          exact this (a + c) t
        refine ⟨π, hπ_in, ?_⟩
        unfold fibreA2
        rw [List.mem_flatMap]
        refine ⟨a + c, mem_dedupSorted.2 hac_mem, ?_⟩
        rw [List.mem_map]
        refine ⟨c - (a + c - z1), List.mem_range.2 (by omega), ?_⟩
        change (List.replicate (a + c - z1 + (c - (a + c - z1))) 1 ++
          (a + c - (a + c - z1 + (c - (a + c - z1)))) :: π.erase (a + c)).reverse = l
        have hc_eq : a + c - z1 + (c - (a + c - z1)) = c := by omega
        have ha_eq : a + c - c = a := by omega
        rw [hc_eq, ha_eq, herase]
        have hrev := congrArg List.reverse hσ_split'
        simp only [σ, List.reverse_reverse, hrest] at hrev
        exact hrev.symm
  · rintro (rfl | ⟨π, hπ, hl⟩)
    · rw [mem_allPartitions]
      exact ⟨pairwise_replicate_one m, fun y hy => by rw [List.mem_replicate] at hy; omega, sum_replicate_one m⟩
    · exact (fibreA2_mem m π hπ l hl).1

end C10_3a
