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

/-!
# Reduction via Remark 10.4 and Theorem 1.7 (`ψ : Q_od^{eu,(A)}(2m) ↪ Q_eu^od(2m)`)

Proves:
`(Q_eu_od_list (2 * m)).length ≥ (Q_od_eu_A_list (2 * m)).length + (allPartitions m).length`.

Hence `p(m) > 4 * q_od_eu_A(2m)` implies `q_eu_od(2m) > 5 * q_od_eu_A(2m)`.
-/

namespace C10_3a

/-! ## Helper: parity splitting and stair operations -/

theorem split_parity_append (l : List Nat) (p : Nat)
    (hdec : l.Pairwise (· ≥ ·))
    (hsep : ∀ a ∈ l, a % 2 = p % 2 → ∀ b ∈ l, b % 2 = (p + 1) % 2 → a > b) :
    l = l.filter (fun x => x % 2 == p % 2) ++ l.filter (fun x => x % 2 == (p + 1) % 2) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hdec
    have iht := ih hdec.2 (fun a ha hpa b hb hpb => hsep a (by simp [ha]) hpa b (by simp [hb]) hpb)
    simp only [List.filter_cons]
    by_cases hx : x % 2 = p % 2
    · have h1 : (x % 2 == p % 2) = true := by simp [hx]
      have h2 : (x % 2 == (p + 1) % 2) = false := by simp; omega
      rw [h1, h2]
      exact congrArg (x :: ·) iht
    · have hx1 : x % 2 = (p + 1) % 2 := by omega
      have h1 : (x % 2 == p % 2) = false := by simp; omega
      have h2 : (x % 2 == (p + 1) % 2) = true := by simp [hx1]
      rw [h1, h2]
      have ht_none : t.filter (fun y => y % 2 == p % 2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [beq_iff_eq]
        intro hyp
        have hgt := hsep y (by simp [hy]) hyp x (by simp) hx1
        have hle := hdec.1 y hy
        omega
      rw [ht_none] at iht ⊢
      simp only [List.nil_append] at iht ⊢
      exact congrArg (x :: ·) iht

/-- Add odd stairs `2*(r-1)+1, 2*(r-2)+1, ..., 1` to a list of length `r`. -/
def addOddStair : List Nat → List Nat
  | [] => []
  | x :: xs => (x + (2 * xs.length + 1)) :: addOddStair xs

/-- Subtract odd stairs `2*(r-1)+1, 2*(r-2)+1, ..., 1` from a list of length `r`. -/
def subOddStair : List Nat → List Nat
  | [] => []
  | x :: xs => (x - (2 * xs.length + 1)) :: subOddStair xs

theorem length_addOddStair (l : List Nat) : (addOddStair l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [addOddStair, ih]

theorem length_subOddStair (l : List Nat) : (subOddStair l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [subOddStair, ih]

theorem subOddStair_addOddStair (l : List Nat) : subOddStair (addOddStair l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [addOddStair, subOddStair, length_addOddStair, ih]
    congr 1; omega

theorem odd_strict_lower (l : List Nat) (hge : l.Pairwise (· > ·))
    (hodd : ∀ x ∈ l, x % 2 = 1) (hmin : ∀ x ∈ l, x ≥ 3) :
    ∀ x xs, l = x :: xs → x ≥ 2 * xs.length + 3 := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a t ih =>
    intro x xs heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rw [List.pairwise_cons] at hge
    cases t with
    | nil => have := hmin a (by simp); simp; omega
    | cons y ys =>
      have hy_ge : y ≥ 2 * ys.length + 3 :=
        ih hge.2 (fun z hz => hodd z (by simp [hz])) (fun z hz => hmin z (by simp [hz])) y ys rfl
      have hxy : a > y := hge.1 y (by simp)
      have hx_odd := hodd a (by simp)
      have hy_odd := hodd y (by simp)
      simp only [List.length_cons]
      omega

theorem addOddStair_subOddStair (l : List Nat) (hge : l.Pairwise (· > ·))
    (hodd : ∀ x ∈ l, x % 2 = 1) (hmin : ∀ x ∈ l, x ≥ 3) :
    addOddStair (subOddStair l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at hge
    have hx_ge := odd_strict_lower (x :: xs) (List.pairwise_cons.2 hge) hodd hmin x xs rfl
    simp only [subOddStair, addOddStair, length_subOddStair,
      ih hge.2 (fun z hz => hodd z (by simp [hz])) (fun z hz => hmin z (by simp [hz]))]
    congr 1; omega

theorem sum_addOddStair (l : List Nat) : (addOddStair l).sum = l.sum + l.length * l.length := by
  induction l with
  | nil => simp [addOddStair]
  | cons x xs ih =>
    simp only [addOddStair, List.sum_cons, List.length_cons, ih]
    have hsq : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + 2 * xs.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

theorem sum_subOddStair (l : List Nat) (hge : l.Pairwise (· > ·))
    (hodd : ∀ x ∈ l, x % 2 = 1) (hmin : ∀ x ∈ l, x ≥ 3) :
    (subOddStair l).sum + l.length * l.length = l.sum := by
  have h1 := sum_addOddStair (subOddStair l)
  rw [length_subOddStair, addOddStair_subOddStair l hge hodd hmin] at h1
  omega

theorem addOddStair_props (l : List Nat) (hdec : l.Pairwise (· ≥ ·))
    (hev : ∀ x ∈ l, x % 2 = 0) :
    (addOddStair l).Pairwise (· > ·) ∧
    (∀ y ∈ addOddStair l, y % 2 = 1) ∧
    (∀ y ∈ addOddStair l, ∃ x ∈ l, y ≥ x + 1) := by
  induction l with
  | nil => simp [addOddStair]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hdec
    have ⟨hpw, hodd, hmem⟩ := ih hdec.2 (fun z hz => hev z (by simp [hz]))
    refine ⟨?_, ?_, ?_⟩
    · simp only [addOddStair, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro y hy
      have hy_le : ∀ (zs : List Nat), zs.Pairwise (· ≥ ·) → (∀ z ∈ zs, z ≤ x) →
          ∀ y ∈ addOddStair zs, y < x + (2 * zs.length + 1) := by
        intro zs hzs hle
        induction zs with
        | nil => simp [addOddStair]
        | cons z zs' ihz =>
          rw [List.pairwise_cons] at hzs
          intro y' hy'
          simp only [addOddStair, List.mem_cons] at hy'
          rcases hy' with rfl | hy'
          · have := hle z (by simp); simp; omega
          · have := ihz hzs.2 (fun w hw => hle w (by simp [hw])) y' hy'
            simp; omega
      exact hy_le xs hdec.2 hdec.1 y hy
    · intro y hy
      simp only [addOddStair, List.mem_cons] at hy
      rcases hy with rfl | hy
      · have := hev x (by simp); omega
      · exact hodd y hy
    · intro y hy
      simp only [addOddStair, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨x, by simp, by omega⟩
      · obtain ⟨w, hw, hge⟩ := hmem y hy
        exact ⟨w, by simp [hw], hge⟩

theorem subOddStair_props (l : List Nat) (hge : l.Pairwise (· > ·))
    (hodd : ∀ x ∈ l, x % 2 = 1) (hmin : ∀ x ∈ l, x ≥ 3) :
    (subOddStair l).Pairwise (· ≥ ·) ∧
    (∀ y ∈ subOddStair l, y % 2 = 0 ∧ y ≥ 2) ∧
    (∀ y ∈ subOddStair l, ∃ x ∈ l, y + 1 ≤ x) := by
  induction l with
  | nil => simp [subOddStair]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hge
    have hx_ge := odd_strict_lower (x :: xs) (List.pairwise_cons.2 hge) hodd hmin x xs rfl
    have ⟨hpw, hev, hmem⟩ := ih hge.2 (fun z hz => hodd z (by simp [hz])) (fun z hz => hmin z (by simp [hz]))
    refine ⟨?_, ?_, ?_⟩
    · simp only [subOddStair, List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro y hy
      cases xs with
      | nil => simp [subOddStair] at hy
      | cons z zs =>
        simp only [subOddStair, List.mem_cons] at hy
        have hxz : x > z := hge.1 z (by simp)
        have hxo := hodd x (by simp)
        have hzo := hodd z (by simp)
        simp only [List.length_cons]
        rcases hy with rfl | hy
        · omega
        · simp only [subOddStair, List.pairwise_cons] at hpw
          have hzy : z - (2 * zs.length + 1) ≥ y := hpw.1 y hy
          omega
    · intro y hy
      simp only [subOddStair, List.mem_cons] at hy
      rcases hy with rfl | hy
      · have := hodd x (by simp); omega
      · exact hev y hy
    · intro y hy
      simp only [subOddStair, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨x, by simp, by omega⟩
      · obtain ⟨w, hw, hle⟩ := hmem y hy
        exact ⟨w, by simp [hw], hle⟩

/-! ## Theorem 1.7 Injection `ψ : Q_od^{eu,(A)}(n) → Q_eu^od(n)` -/

def psi (l : List Nat) : List Nat :=
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  let r := min E.length O.length
  let newO := addOddStair (E.take r) ++ O.take (O.length - r)
  let newE := E.drop r ++ subOddStair (O.drop (O.length - r))
  newO ++ newE

def psiInv (l : List Nat) : List Nat :=
  let O := l.filter (fun x => x % 2 == 1)
  let E := l.filter (fun x => x % 2 == 0)
  let r := min E.length O.length
  let origE := subOddStair (O.take r) ++ E.take (E.length - r)
  let origO := O.drop r ++ addOddStair (E.drop (E.length - r))
  origE ++ origO

theorem psi_mem_Q_eu_od (n : Nat) (l : List Nat) (hl : IsQ_od_eu_A n l) :
    IsQ_eu_od n (psi l) ∧ ∃ o ∈ psi l, o % 2 = 1 := by
  obtain ⟨⟨hdec, hge1, hsum⟩, hge2, hOdist, hsep, ⟨o0, ho0, ho0p⟩⟩ := hl
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  have hsplit : l = E ++ O := split_parity_append l 0 hdec
    (fun a ha hpa b hb hpb => hsep a ha (by omega) b hb (by omega))
  have hEdec : E.Pairwise (· ≥ ·) := hdec.filter _
  have hOdist' : O.Pairwise (· > ·) := hOdist
  have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
    simp only [E, List.mem_filter, beq_iff_eq] at hx; exact hx.2
  have hEge2 : ∀ x ∈ E, x ≥ 2 := fun x hx => hge2 x (List.mem_filter.1 hx).1
  have hOodd : ∀ x ∈ O, x % 2 = 1 := fun x hx => by
    simp only [O, List.mem_filter, beq_iff_eq] at hx; exact hx.2
  have hOge3 : ∀ x ∈ O, x ≥ 3 := fun x hx => by
    have := hge2 x (List.mem_filter.1 hx).1
    have := hOodd x hx; omega
  have hEO : ∀ e ∈ E, ∀ o ∈ O, e > o := fun e he o ho =>
    hsep e (List.mem_filter.1 he).1 (hEev e he) o (List.mem_filter.1 ho).1 (hOodd o ho)
  let r := min E.length O.length
  have hEsplit := List.take_append_drop r E
  have hOsplit := List.take_append_drop (O.length - r) O
  have hE1_len : (E.take r).length = r := by simp [r]
  have hO2_len : (O.drop (O.length - r)).length = r := by simp [r]; omega
  have hE1_dec : (E.take r).Pairwise (· ≥ ·) := by
    have := hEdec; rw [← hEsplit, List.pairwise_append] at this; exact this.1
  have hE2_dec : (E.drop r).Pairwise (· ≥ ·) := by
    have := hEdec; rw [← hEsplit, List.pairwise_append] at this; exact this.2.1
  have hO1_dist : (O.take (O.length - r)).Pairwise (· > ·) := by
    have := hOdist'; rw [← hOsplit, List.pairwise_append] at this; exact this.1
  have hO2_dist : (O.drop (O.length - r)).Pairwise (· > ·) := by
    have := hOdist'; rw [← hOsplit, List.pairwise_append] at this; exact this.2.1
  have hE1_ev : ∀ x ∈ E.take r, x % 2 = 0 := fun x hx => hEev x (List.mem_of_mem_take hx)
  have hE2_ev : ∀ x ∈ E.drop r, x % 2 = 0 := fun x hx => hEev x (List.mem_of_mem_drop hx)
  have hO1_odd : ∀ x ∈ O.take (O.length - r), x % 2 = 1 := fun x hx => hOodd x (List.mem_of_mem_take hx)
  have hO2_odd : ∀ x ∈ O.drop (O.length - r), x % 2 = 1 := fun x hx => hOodd x (List.mem_of_mem_drop hx)
  have hO2_ge3 : ∀ x ∈ O.drop (O.length - r), x ≥ 3 := fun x hx => hOge3 x (List.mem_of_mem_drop hx)
  have ⟨hA_pw, hA_odd, hA_lb⟩ := addOddStair_props (E.take r) hE1_dec hE1_ev
  have ⟨hS_pw, hS_ev, hS_ub⟩ := subOddStair_props (O.drop (O.length - r)) hO2_dist hO2_odd hO2_ge3
  let newO := addOddStair (E.take r) ++ O.take (O.length - r)
  let newE := E.drop r ++ subOddStair (O.drop (O.length - r))
  -- Every element of newO is odd and ≥ 3; every element of newE is even and ≥ 2
  have hnewO_odd : ∀ x ∈ newO, x % 2 = 1 := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · exact hA_odd x h
    · exact hO1_odd x h
  have hnewE_ev : ∀ x ∈ newE, x % 2 = 0 := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · exact hE2_ev x h
    · exact (hS_ev x h).1
  have hnewO_ge3 : ∀ x ∈ newO, x ≥ 3 := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · obtain ⟨e, he, hge⟩ := hA_lb x h
      have := hEge2 e (List.mem_of_mem_take he); omega
    · exact hOge3 x (List.mem_of_mem_take h)
  have hnewE_ge2 : ∀ x ∈ newE, x ≥ 2 := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · exact hEge2 x (List.mem_of_mem_drop h)
    · exact (hS_ev x h).2
  -- newO is strictly decreasing
  have hnewO_dist : newO.Pairwise (· > ·) := by
    rw [List.pairwise_append]
    refine ⟨hA_pw, hO1_dist, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, hge⟩ := hA_lb a ha
    have hgt := hEO e (List.mem_of_mem_take he) b (List.mem_of_mem_take hb)
    omega
  -- newE is weakly decreasing
  have hnewE_dec : newE.Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hE2_dec, hS_pw, ?_⟩
    intro a ha b hb
    obtain ⟨o, ho, hle⟩ := hS_ub b hb
    have hgt := hEO a (List.mem_of_mem_drop ha) o (List.mem_of_mem_drop ho)
    omega
  -- Every element of newO > every element of newE
  have hnewOE : ∀ o ∈ newO, ∀ e ∈ newE, o > e := by
    intro o ho e he
    rw [List.mem_append] at ho he
    rcases ho with ho | ho
    · obtain ⟨e1, he1, hge⟩ := hA_lb o ho
      rcases he with he | he
      · -- e1 ∈ E.take r, e ∈ E.drop r → e1 ≥ e, so o ≥ e1 + 1 > e
        have hpw := hEdec; rw [← hEsplit, List.pairwise_append] at hpw
        have := hpw.2.2 e1 he1 e he; omega
      · obtain ⟨o2, ho2, hle⟩ := hS_ub e he
        have hgt := hEO e1 (List.mem_of_mem_take he1) o2 (List.mem_of_mem_drop ho2)
        omega
    · rcases he with he | he
      · -- Impossible: if O.take (O.length - r) is nonempty then r = E.length, so E.drop r = []
        have hlen_pos : 0 < (O.take (O.length - r)).length := by
          cases h : O.take (O.length - r) with
          | nil => rw [h] at ho; simp at ho
          | cons _ _ => simp
        have hEr : E.length ≤ r := by simp [r] at hlen_pos ⊢; omega
        have hdrop_nil : E.drop r = [] := List.drop_eq_nil_of_le hEr
        rw [hdrop_nil] at he; simp at he
      · -- o ∈ O.take (O.length - r), e ∈ subOddStair (O.drop (O.length - r))
        obtain ⟨o2, ho2, hle⟩ := hS_ub e he
        have hpw := hOdist'; rw [← hOsplit, List.pairwise_append] at hpw
        have := hpw.2.2 o ho o2 ho2; omega
  -- Sum is preserved
  have hnew_sum : (newO ++ newE).sum = n := by
    have hsum_split : l.sum = E.sum + O.sum := by
      conv => lhs; rw [hsplit]; rw [List.sum_append]
    have hEsum : E.sum = (E.take r).sum + (E.drop r).sum := by
      conv => lhs; rw [← hEsplit]; rw [List.sum_append]
    have hOsum : O.sum = (O.take (O.length - r)).sum + (O.drop (O.length - r)).sum := by
      conv => lhs; rw [← hOsplit]; rw [List.sum_append]
    have hA_sum := sum_addOddStair (E.take r)
    have hS_sum := sum_subOddStair (O.drop (O.length - r)) hO2_dist hO2_odd hO2_ge3
    rw [hE1_len] at hA_sum
    rw [hO2_len] at hS_sum
    simp only [newO, newE, List.sum_append]
    omega
  -- Filter of (newO ++ newE) for odd parts is newO
  have hfilt_odd : (newO ++ newE).filter (fun x => x % 2 == 1) = newO := by
    rw [List.filter_append]
    have h1 : newO.filter (fun x => x % 2 == 1) = newO := by
      rw [List.filter_eq_self]; intro x hx; simp [hnewO_odd x hx]
    have h2 : newE.filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; have := hnewE_ev x hx; simp; omega
    rw [h1, h2, List.append_nil]
  -- newO is nonempty since newO.length = O.length ≥ 1
  have hO_pos : 0 < O.length := by
    have hmem : o0 ∈ O := List.mem_filter.2 ⟨ho0, by simp [ho0p]⟩
    cases h : O with
    | nil => rw [h] at hmem; simp at hmem
    | cons _ _ => simp
  have hnewO_len : newO.length = O.length := by
    simp only [newO, List.length_append, length_addOddStair, List.length_take, r]
    omega
  have hex_odd : ∃ o ∈ newO ++ newE, o % 2 = 1 := by
    cases h : newO with
    | nil => rw [h] at hnewO_len; simp at hnewO_len; omega
    | cons a t => exact ⟨a, by simp, hnewO_odd a (by simp [h])⟩
  change IsQ_eu_od n (newO ++ newE) ∧ ∃ o ∈ newO ++ newE, o % 2 = 1
  refine ⟨⟨⟨?_, ?_, hnew_sum⟩, ?_, ?_, ?_⟩, hex_odd⟩
  · rw [List.pairwise_append]
    exact ⟨hnewO_dist.imp (fun h => by omega), hnewE_dec, fun o ho e he => by have := hnewOE o ho e he; omega⟩
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · have := hnewO_ge3 x h; omega
    · have := hnewE_ge2 x h; omega
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with h | h
    · have := hnewO_ge3 x h; omega
    · exact hnewE_ge2 x h
  · rw [hfilt_odd]; exact hnewO_dist
  · intro o ho hop e he hep
    rw [List.mem_append] at ho he
    rcases ho with ho | ho
    · rcases he with he | he
      · have := hnewO_odd e he; omega
      · exact hnewOE o ho e he
    · have := hnewE_ev o ho; omega

theorem psiInv_psi (n : Nat) (l : List Nat) (hl : IsQ_od_eu_A n l) : psiInv (psi l) = l := by
  obtain ⟨⟨hdec, _, _⟩, hge2, hOdist, hsep, _⟩ := hl
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  have hsplit : l = E ++ O := split_parity_append l 0 hdec
    (fun a ha hpa b hb hpb => hsep a ha (by omega) b hb (by omega))
  have hEdec : E.Pairwise (· ≥ ·) := hdec.filter _
  have hOdist' : O.Pairwise (· > ·) := hOdist
  have hEev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by
    simp only [E, List.mem_filter, beq_iff_eq] at hx; exact hx.2
  have hOodd : ∀ x ∈ O, x % 2 = 1 := fun x hx => by
    simp only [O, List.mem_filter, beq_iff_eq] at hx; exact hx.2
  have hOge3 : ∀ x ∈ O, x ≥ 3 := fun x hx => by
    have := hge2 x (List.mem_filter.1 hx).1; have := hOodd x hx; omega
  let r := min E.length O.length
  have hEsplit := List.take_append_drop r E
  have hOsplit := List.take_append_drop (O.length - r) O
  have hE1_dec : (E.take r).Pairwise (· ≥ ·) := by
    have := hEdec; rw [← hEsplit, List.pairwise_append] at this; exact this.1
  have hO2_dist : (O.drop (O.length - r)).Pairwise (· > ·) := by
    have := hOdist'; rw [← hOsplit, List.pairwise_append] at this; exact this.2.1
  have hE1_ev : ∀ x ∈ E.take r, x % 2 = 0 := fun x hx => hEev x (List.mem_of_mem_take hx)
  have hE2_ev : ∀ x ∈ E.drop r, x % 2 = 0 := fun x hx => hEev x (List.mem_of_mem_drop hx)
  have hO1_odd : ∀ x ∈ O.take (O.length - r), x % 2 = 1 := fun x hx => hOodd x (List.mem_of_mem_take hx)
  have hO2_odd : ∀ x ∈ O.drop (O.length - r), x % 2 = 1 := fun x hx => hOodd x (List.mem_of_mem_drop hx)
  have hO2_ge3 : ∀ x ∈ O.drop (O.length - r), x ≥ 3 := fun x hx => hOge3 x (List.mem_of_mem_drop hx)
  have hA_odd := (addOddStair_props (E.take r) hE1_dec hE1_ev).2.1
  have hS_ev := (subOddStair_props (O.drop (O.length - r)) hO2_dist hO2_odd hO2_ge3).2.1
  let newO := addOddStair (E.take r) ++ O.take (O.length - r)
  let newE := E.drop r ++ subOddStair (O.drop (O.length - r))
  have hfiltO : (newO ++ newE).filter (fun x => x % 2 == 1) = newO := by
    rw [List.filter_append]
    have h1 : newO.filter (fun x => x % 2 == 1) = newO := by
      rw [List.filter_eq_self]; intro x hx; rw [List.mem_append] at hx
      rcases hx with h | h
      · simp [hA_odd x h]
      · simp [hO1_odd x h]
    have h2 : newE.filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_append] at hx
      rcases hx with h | h
      · have := hE2_ev x h; simp; omega
      · have := (hS_ev x h).1; simp; omega
    rw [h1, h2, List.append_nil]
  have hfiltE : (newO ++ newE).filter (fun x => x % 2 == 0) = newE := by
    rw [List.filter_append]
    have h1 : newO.filter (fun x => x % 2 == 0) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_append] at hx
      rcases hx with h | h
      · have := hA_odd x h; simp; omega
      · have := hO1_odd x h; simp; omega
    have h2 : newE.filter (fun x => x % 2 == 0) = newE := by
      rw [List.filter_eq_self]; intro x hx; rw [List.mem_append] at hx
      rcases hx with h | h
      · simp [hE2_ev x h]
      · simp [(hS_ev x h).1]
    rw [h1, h2, List.nil_append]
  have hlenO : newO.length = O.length := by
    simp only [newO, List.length_append, length_addOddStair, List.length_take, r]; omega
  have hlenE : newE.length = E.length := by
    simp only [newE, List.length_append, length_subOddStair, List.length_drop, r]; omega
  have hA_len : (addOddStair (E.take r)).length = r := by
    rw [length_addOddStair, List.length_take]; simp [r]
  have hE2_len : (E.drop r).length = E.length - r := by simp
  change psiInv (newO ++ newE) = l
  unfold psiInv
  simp only [hfiltO, hfiltE, hlenO, hlenE]
  change subOddStair (newO.take r) ++ newE.take (E.length - r) ++
    (newO.drop r ++ addOddStair (newE.drop (E.length - r))) = l
  have hnt1 : newO.take r = addOddStair (E.take r) := List.take_left' hA_len
  have hnd1 : newO.drop r = O.take (O.length - r) := List.drop_left' hA_len
  have hnt2 : newE.take (E.length - r) = E.drop r := List.take_left' hE2_len
  have hnd2 : newE.drop (E.length - r) = subOddStair (O.drop (O.length - r)) := List.drop_left' hE2_len
  rw [hnt1, hnd1, hnt2, hnd2, subOddStair_addOddStair,
    addOddStair_subOddStair _ hO2_dist hO2_odd hO2_ge3, hEsplit, hOsplit, ← hsplit]

/-! ## Pure-even injection `allPartitions m ↪ Q_eu_od_list (2 * m)` -/

def dblPart (l : List Nat) : List Nat := l.map (· * 2)

theorem dblPart_mem_Q_eu_od (m : Nat) (l : List Nat) (hl : l ∈ allPartitions m) :
    dblPart l ∈ Q_eu_od_list (2 * m) := by
  rw [mem_allPartitions] at hl
  rw [mem_Q_eu_od_list]
  obtain ⟨hdec, hge1, hsum⟩ := hl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold dblPart; rw [List.pairwise_map]; exact hdec.imp (fun h => by omega)
  · intro x hx; unfold dblPart at hx; rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; have := hge1 y hy; omega
  · unfold dblPart
    have : ∀ (xs : List Nat), (xs.map (· * 2)).sum = 2 * xs.sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a t ih => simp [ih]; omega
    rw [this, hsum]
  · intro x hx; unfold dblPart at hx; rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; have := hge1 y hy; omega
  · have hnil : (dblPart l).filter (fun x => x % 2 == 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; unfold dblPart at hx; rw [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx; simp
    rw [hnil]; exact List.Pairwise.nil
  · intro o ho hop
    unfold dblPart at ho; rw [List.mem_map] at ho
    obtain ⟨y, _, rfl⟩ := ho; omega

theorem dblPart_inj : ∀ l₁ l₂ : List Nat, dblPart l₁ = dblPart l₂ → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [dblPart] at h
  | _ :: _, [], h => by simp [dblPart] at h
  | a :: t₁, b :: t₂, h => by
    simp only [dblPart, List.map_cons, List.cons.injEq] at h
    rw [dblPart_inj t₁ t₂ h.2]
    congr 1; omega

theorem dblPart_no_odd (l : List Nat) : ∀ x ∈ dblPart l, x % 2 = 0 := by
  intro x hx; unfold dblPart at hx; rw [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx; omega

/-- **Remark 10.4 + Theorem 1.7**:
`q_eu_od(2m) ≥ q_od_eu_A(2m) + p(m)`. -/
theorem q_eu_od_ge_add_p (m : Nat) :
    (Q_eu_od_list (2 * m)).length ≥
    (Q_od_eu_A_list (2 * m)).length + (allPartitions m).length := by
  let L1 := (Q_od_eu_A_list (2 * m)).map psi
  let L2 := (allPartitions m).map dblPart
  have h1_nodup : L1.Nodup := by
    apply nodup_map_of_injOn (nodup_Q_od_eu_A_list (2 * m))
    intro x hx y hy heq
    rw [mem_Q_od_eu_A_list] at hx hy
    have := congrArg psiInv heq
    rwa [psiInv_psi (2 * m) x hx, psiInv_psi (2 * m) y hy] at this
  have h2_nodup : L2.Nodup :=
    nodup_map_of_injOn (nodup_allPartitions m) (fun _ _ _ _ h => dblPart_inj _ _ h)
  have hdisj : ∀ a ∈ L1, ∀ b ∈ L2, a ≠ b := by
    intro a ha b hb heq
    subst heq
    simp only [L1, L2, List.mem_map] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, _, hy_eq⟩ := hb
    rw [mem_Q_od_eu_A_list] at hx
    obtain ⟨o, ho, hop⟩ := (psi_mem_Q_eu_od (2 * m) x hx).2
    rw [← hy_eq] at ho
    have := dblPart_no_odd y o ho
    omega
  have happ_nodup : (L1 ++ L2).Nodup := List.nodup_append.2 ⟨h1_nodup, h2_nodup, hdisj⟩
  have hsub : ∀ z ∈ L1 ++ L2, z ∈ Q_eu_od_list (2 * m) := by
    intro z hz
    rw [List.mem_append] at hz
    rcases hz with h | h
    · simp only [L1, List.mem_map] at h
      obtain ⟨x, hx, rfl⟩ := h
      rw [mem_Q_od_eu_A_list] at hx
      rw [mem_Q_eu_od_list]
      exact (psi_mem_Q_eu_od (2 * m) x hx).1
    · simp only [L2, List.mem_map] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact dblPart_mem_Q_eu_od m y hy
  have hle := length_le_of_nodup_subset happ_nodup hsub
  simp only [List.length_append, L1, L2, List.length_map] at hle
  exact hle

end C10_3a
