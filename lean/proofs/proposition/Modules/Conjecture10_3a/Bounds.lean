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

import Conjecture10_3a.Bijections

/-!
# Lemmas A3, A4, A5 for Conjecture 10.3, Part (a)

Proves `p(m) > 4 * q_od^{eu,(A)}(2m)` for all `m ≥ 260`:
- **Lemma A3**: `vCount π ≤ min (π.headD 0 - 1) (distinctCount π)`, so `deficit π = 0` for `z₁ ≥ 5`.
- **Divisor bound**: `(divCount n)^2 ≤ 4 * n`, hence `∑_{s<n} divCount s * divCount (n - s) ≤ 2 * n^2`.
- **Lemma A4**: Total deficit `∑_{π ∈ P_ge2_inc m} deficit π ≤ 5 * m^2 + 60 * m + 15`.
- **Lemma A5**: Total surplus from 3-part distinct partitions `(x, y, z)` (`4 ≤ x ≤ m/4`, `x < y < z`)
  exceeds `5 * m^2 + 60 * m + 15` for all `m ≥ 260`.
-/

namespace C10_3a

/-! ## Basic helpers on `List.sum` and `List.map` -/

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]; omega

theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.mul_add]

theorem sum_map_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (h₁ : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) (f : α → Nat) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := hsub a (by simp)
    have hp := List.perm_cons_erase ha
    have hsum2 : (l₂.map f).sum = f a + ((l₂.erase a).map f).sum := by
      have := sum_perm_eq (hp.map f)
      simp at this; exact this
    simp only [List.map_cons, List.sum_cons, hsum2]
    have ht := ih h₁.2 (fun x hx => by
      have hne : x ≠ a := fun heq => h₁.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (by simp [hx])))
    omega

theorem sum_map_filter_add {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      omega

theorem sum_map_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  have := sum_map_filter_add l p f; omega

/-! ## Lemma A3: `vCount π ≤ min (π.headD 0 - 1) (distinctCount π)` -/

theorem headD_eq_getElem0 (π : List Nat) : π.headD 0 = π[0]?.getD 0 := by
  cases π <;> rfl

theorem vCount_le_head_sub_one (π : List Nat) : vCount π ≤ π.headD 0 - 1 := by
  unfold vCount
  have hsub : ∀ k ∈ Vlist π, k ∈ (List.range (π.headD 0 - 1)).map (· + 1) := by
    intro k hk
    rw [mem_Vlist] at hk
    rw [headD_eq_getElem0, List.mem_map]
    exact ⟨k - 1, List.mem_range.2 (by omega), by omega⟩
  have hle := length_le_of_nodup_subset (nodup_Vlist π) hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

theorem vCount_le_distinctCount (π : List Nat) (hinc : π.Pairwise (· ≤ ·)) :
    vCount π ≤ distinctCount π := by
  unfold vCount distinctCount
  let f : Nat → Nat := fun k => π[2 * k - 1]?.getD 0
  have hf_inj : ∀ k₁ ∈ Vlist π, ∀ k₂ ∈ Vlist π, f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_Vlist] at hk₁ hk₂
    by_cases hlt : k₁ < k₂
    · -- 2*k₁ < 2*k₂ ≤ π.length, so 2*k₁ ≠ π.length, hence π[2*k₁] ≥ π[2*k₁ - 1] + k₁
      have hgap : π[2 * k₁]?.getD 0 ≥ π[2 * k₁ - 1]?.getD 0 + k₁ := by
        rcases hk₁.2.2.2 with hEq | h
        · omega
        · exact h
      have h1 : 2 * k₁ < π.length := by omega
      have h2 : 2 * k₂ - 1 < π.length := by omega
      have hle : π[2 * k₁]?.getD 0 ≤ π[2 * k₂ - 1]?.getD 0 := by
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some]
        by_cases hEq : 2 * k₁ = 2 * k₂ - 1
        · simp [hEq]
        · exact List.pairwise_iff_getElem.1 hinc (2 * k₁) (2 * k₂ - 1) h1 h2 (by omega)
      simp only [f] at heq; omega
    · by_cases hgt : k₂ < k₁
      · have hgap : π[2 * k₂]?.getD 0 ≥ π[2 * k₂ - 1]?.getD 0 + k₂ := by
          rcases hk₂.2.2.2 with hEq | h
          · omega
          · exact h
        have h1 : 2 * k₂ < π.length := by omega
        have h2 : 2 * k₁ - 1 < π.length := by omega
        have hle : π[2 * k₂]?.getD 0 ≤ π[2 * k₁ - 1]?.getD 0 := by
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some]
          by_cases hEq : 2 * k₂ = 2 * k₁ - 1
          · simp [hEq]
          · exact List.pairwise_iff_getElem.1 hinc (2 * k₂) (2 * k₁ - 1) h1 h2 (by omega)
        simp only [f] at heq; omega
      · omega
  have hnodup : ((Vlist π).map f).Nodup := nodup_map_of_injOn (nodup_Vlist π) hf_inj
  have hsub : ∀ x ∈ (Vlist π).map f, x ∈ dedupSorted π := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [mem_Vlist] at hk
    rw [mem_dedupSorted]
    have hlt : 2 * k - 1 < π.length := by omega
    simp only [f, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hle := length_le_of_nodup_subset hnodup hsub
  simp only [List.length_map] at hle
  exact hle

/-! ## Deficit and Surplus Accounting -/

def fibreVal (π : List Nat) : Nat := (π.headD 0 - 1) * distinctCount π
def deficit (π : List Nat) : Nat := 4 * vCount π - fibreVal π
def surplus (π : List Nat) : Nat := fibreVal π - 4 * vCount π

theorem balance_eq (m : Nat) (hm : m ≥ 2) :
    (allPartitions m).length + ((P_ge2_inc m).map deficit).sum =
    1 + 4 * (Q_od_eu_A_list (2 * m)).length + ((P_ge2_inc m).map surplus).sum := by
  rw [p_eq_one_add_sum_fibre m hm, q_od_eq_sum_V m, ← sum_map_mul_left]
  have h1 : ((P_ge2_inc m).map fibreVal).sum + ((P_ge2_inc m).map deficit).sum =
      ((P_ge2_inc m).map (fun π => 4 * vCount π)).sum + ((P_ge2_inc m).map surplus).sum := by
    rw [← sum_map_add, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro π _
    unfold deficit surplus fibreVal
    omega
  change 1 + ((P_ge2_inc m).map fibreVal).sum + ((P_ge2_inc m).map deficit).sum = _
  omega

theorem deficit_eq_zero_of_ge5 (π : List Nat) (hinc : π.Pairwise (· ≤ ·)) (h5 : π.headD 0 ≥ 5) :
    deficit π = 0 := by
  unfold deficit fibreVal
  have h1 := vCount_le_distinctCount π hinc
  have h2 : 4 * distinctCount π ≤ (π.headD 0 - 1) * distinctCount π :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## Elementary Divisor Bound: `(divCount n)^2 ≤ 4 * n` -/

def divList (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (1 ≤ d ∧ n % d = 0))

def divCount (n : Nat) : Nat := (divList n).length

theorem mem_divList {n d : Nat} : d ∈ divList n ↔ 1 ≤ d ∧ d ≤ n ∧ n % d = 0 := by
  unfold divList
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem divCount_zero : divCount 0 = 0 := by decide

theorem divCount_le_self (n : Nat) : divCount n ≤ n := by
  unfold divCount
  have hsub : ∀ d ∈ divList n, d ∈ (List.range n).map (· + 1) := by
    intro d hd; rw [mem_divList] at hd; rw [List.mem_map]
    exact ⟨d - 1, List.mem_range.2 (by omega), by omega⟩
  have := length_le_of_nodup_subset (List.nodup_range.filter _) hsub
  simp only [List.length_map, List.length_range] at this; exact this

theorem divCount_sq_le (n : Nat) : divCount n * divCount n ≤ 4 * n := by
  by_cases hn : n = 0
  · subst hn; simp [divCount_zero]
  let r := Nat.sqrt n
  have hr_le : r * r ≤ n := Nat.sqrt_le n
  have hr_lt : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  let lo := (divList n).filter (fun d => decide (d ≤ r))
  let hi := (divList n).filter (fun d => decide (d > r))
  have hlen : divCount n = lo.length + hi.length := by
    unfold divCount
    have : ∀ (l : List Nat), l.length = (l.filter (fun d => decide (d ≤ r))).length +
        (l.filter (fun d => decide (d > r))).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.filter_cons]
        by_cases h : a ≤ r
        · have h1 : decide (a ≤ r) = true := decide_eq_true h
          have h2 : decide (a > r) = false := decide_eq_false (by omega)
          simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
        · have h1 : decide (a ≤ r) = false := decide_eq_false h
          have h2 : decide (a > r) = true := decide_eq_true (by omega)
          simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
    exact this (divList n)
  have hlo : lo.length ≤ r := by
    have hsub : ∀ d ∈ lo, d ∈ (List.range r).map (· + 1) := by
      intro d hd; simp only [lo, List.mem_filter, mem_divList, decide_eq_true_eq] at hd
      rw [List.mem_map]; exact ⟨d - 1, List.mem_range.2 (by omega), by omega⟩
    have := length_le_of_nodup_subset ((List.nodup_range.filter _).filter _) hsub
    simp only [List.length_map, List.length_range] at this; exact this
  have hhi : hi.length ≤ r := by
    have hinj : ∀ a ∈ hi, ∀ b ∈ hi, n / a = n / b → a = b := by
      intro a ha b hb heq
      simp only [hi, List.mem_filter, mem_divList, decide_eq_true_eq] at ha hb
      have hma : a * (n / a) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha.1.2.2)
      have hmb : b * (n / b) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb.1.2.2)
      have hpos : 0 < n / a := by
        rcases Nat.eq_zero_or_pos (n / a) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hma; omega
        · exact hpos
      rw [heq] at hma hpos
      exact Nat.eq_of_mul_eq_mul_right hpos (hma.trans hmb.symm)
    have hnodup : (hi.map (fun d => n / d)).Nodup :=
      nodup_map_of_injOn ((List.nodup_range.filter _).filter _) hinj
    have hsub : ∀ q ∈ hi.map (fun d => n / d), q ∈ (List.range r).map (· + 1) := by
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      simp only [hi, List.mem_filter, mem_divList, decide_eq_true_eq] at hd
      have hmd : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd.1.2.2)
      have hq_pos : 1 ≤ n / d := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
        · rw [h0, Nat.mul_zero] at hmd; omega
        · exact hpos
      have hq_le : n / d ≤ r := by
        by_cases hgt : n / d ≥ r + 1
        · have : (r + 1) * (r + 1) ≤ d * (n / d) := Nat.mul_le_mul (by omega) hgt
          omega
        · omega
      rw [List.mem_map]; exact ⟨n / d - 1, List.mem_range.2 (by omega), by omega⟩
    have := length_le_of_nodup_subset hnodup hsub
    simp at this; exact this
  have h2r : divCount n ≤ 2 * r := by omega
  have hsq : divCount n * divCount n ≤ (2 * r) * (2 * r) := Nat.mul_le_mul h2r h2r
  have h4r : (2 * r) * (2 * r) = 4 * (r * r) := by
    calc (2 * r) * (2 * r) = 2 * (r * (2 * r)) := Nat.mul_assoc _ _ _
      _ = 2 * (2 * (r * r)) := by rw [Nat.mul_left_comm r 2 r]
      _ = 4 * (r * r) := by rw [← Nat.mul_assoc]
  omega

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hab : a * b = a * a + a * (b - a) := by
      rw [← Nat.mul_add, show a + (b - a) = b by omega]
    have hbb : b * b = a * a + 2 * (a * (b - a)) + (b - a) * (b - a) := by
      have hba : b = a + (b - a) := by omega
      conv => lhs; rw [hba]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]
      omega
    omega
  · have hab : a * b = b * b + b * (a - b) := by
      rw [Nat.mul_comm, ← Nat.mul_add, show b + (a - b) = a by omega]
    have haa : a * a = b * b + 2 * (b * (a - b)) + (a - b) * (a - b) := by
      have hba : a = b + (a - b) := by omega
      conv => lhs; rw [hba]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - b) b]
      omega
    omega

theorem sum_divCount_mul_le (n : Nat) :
    ((List.range n).map (fun s => divCount s * divCount (n - s))).sum ≤ 2 * n * n := by
  have h1 := sum_map_le (List.range n)
    (fun s => divCount s * divCount (n - s))
    (fun _ => 2 * n)
    (fun s hs => by
      rw [List.mem_range] at hs
      have hds := divCount_sq_le s
      have hdt := divCount_sq_le (n - s)
      have ham := two_mul_le_sq_add_sq (divCount s) (divCount (n - s))
      omega)
  rw [sum_map_const, List.length_range] at h1
  exact h1

/-! ## Helper: Weakly increasing list structure by distinct count -/

/-- A weakly increasing list with `distinctCount l = 1` is `List.replicate c x`. -/
theorem eq_replicate_of_distinctCount_one (l : List Nat) (hinc : l.Pairwise (· ≤ ·))
    (h1 : distinctCount l = 1) :
    ∃ x c, c ≥ 1 ∧ l = List.replicate c x := by
  induction l with
  | nil => simp [distinctCount, dedupSorted] at h1
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, 1, by omega, rfl⟩
    | cons b t' =>
      rw [List.pairwise_cons] at hinc
      unfold distinctCount dedupSorted at h1
      split at h1
      · rename_i heq; subst heq
        obtain ⟨x, c, hc, ht⟩ := ih hinc.2 h1
        have hax : a = x := by
          cases c with
          | zero => omega
          | succ c' => simp [List.replicate_succ] at ht; exact ht.1
        subst hax
        exact ⟨a, c + 1, by omega, by rw [List.replicate_succ, ← ht]⟩
      · simp only [List.length_cons] at h1
        have hne : dedupSorted (b :: t') ≠ [] := by
          intro hnil
          have := mem_dedupSorted.2 (show b ∈ b :: t' by simp)
          rw [hnil] at this; simp at this
        cases h : dedupSorted (b :: t') with
        | nil => exact absurd h hne
        | cons _ _ => rw [h] at h1; simp at h1

/-- Count of weakly increasing lists of positive naturals with sum `n` and `distinctCount = 1`
is at most `divCount n`. -/
theorem count_d1_le_divCount (n : Nat) (L : List (List Nat)) (hnd : L.Nodup)
    (hL : ∀ l ∈ L, l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, x ≥ 1) ∧ l.sum = n ∧ distinctCount l = 1) :
    L.length ≤ divCount n := by
  have hinj : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.headD 0 = l₂.headD 0 → l₁ = l₂ := by
    intro l₁ h₁ l₂ h₂ heq
    obtain ⟨x₁, c₁, hc₁, rfl⟩ := eq_replicate_of_distinctCount_one l₁ (hL l₁ h₁).1 (hL l₁ h₁).2.2.2
    obtain ⟨x₂, c₂, hc₂, rfl⟩ := eq_replicate_of_distinctCount_one l₂ (hL l₂ h₂).1 (hL l₂ h₂).2.2.2
    have hx : x₁ = x₂ := by
      cases c₁ with | zero => omega | succ c₁' =>
      cases c₂ with | zero => omega | succ c₂' =>
      simpa [List.replicate_succ] using heq
    subst hx
    have hs1 : c₁ * x₁ = n := by
      have := (hL _ h₁).2.2.1
      have hsr : ∀ c x, (List.replicate c x).sum = c * x := by
        intro c x; induction c with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
      rw [hsr] at this; exact this
    have hs2 : c₂ * x₁ = n := by
      have := (hL _ h₂).2.2.1
      have hsr : ∀ c x, (List.replicate c x).sum = c * x := by
        intro c x; induction c with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
      rw [hsr] at this; exact this
    have hx_pos : 0 < x₁ := by
      have := (hL _ h₁).2.1 x₁ (List.mem_replicate.2 ⟨by omega, rfl⟩); omega
    have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right hx_pos (hs1.trans hs2.symm)
    rw [hc]
  have hmap_nd : (L.map (fun l => l.headD 0)).Nodup := nodup_map_of_injOn hnd hinj
  have hsub : ∀ x ∈ L.map (fun l => l.headD 0), x ∈ divList n := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨a, c, hc, rfl⟩ := eq_replicate_of_distinctCount_one l (hL l hl).1 (hL l hl).2.2.2
    have hhd : (List.replicate c a).headD 0 = a := by
      cases c with | zero => omega | succ c' => rfl
    rw [hhd, mem_divList]
    have ha1 : a ≥ 1 := (hL _ hl).2.1 a (List.mem_replicate.2 ⟨by omega, rfl⟩)
    have hsr : (List.replicate c a).sum = c * a := by
      clear hl; induction c with
      | zero => simp
      | succ k _ih => simp [List.replicate_succ, Nat.add_mul]; omega
    have hsum := (hL _ hl).2.2.1
    rw [hsr] at hsum
    refine ⟨ha1, ?_, ?_⟩
    · have : 1 * a ≤ c * a := Nat.mul_le_mul_right a hc; omega
    · rw [← hsum, Nat.mul_mod_left]
  have := length_le_of_nodup_subset hmap_nd hsub
  simp only [List.length_map] at this
  exact this

/-- A weakly increasing list with `distinctCount l = 2` is `List.replicate c x ++ List.replicate d y`
with `x < y` and `c, d ≥ 1`. -/
theorem eq_two_blocks_of_distinctCount_two (l : List Nat) (hinc : l.Pairwise (· ≤ ·))
    (h2 : distinctCount l = 2) :
    ∃ x y c d, x < y ∧ c ≥ 1 ∧ d ≥ 1 ∧ l = List.replicate c x ++ List.replicate d y := by
  induction l with
  | nil => simp [distinctCount, dedupSorted] at h2
  | cons a t ih =>
    cases t with
    | nil => simp [distinctCount, dedupSorted] at h2
    | cons b t' =>
      rw [List.pairwise_cons] at hinc
      unfold distinctCount dedupSorted at h2
      split at h2
      · rename_i heq; subst heq
        obtain ⟨x, y, c, d, hxy, hc, hd, ht⟩ := ih hinc.2 h2
        have hax : a = x := by
          cases c with
          | zero => omega
          | succ c' => simp [List.replicate_succ] at ht; exact ht.1
        subst hax
        exact ⟨a, y, c + 1, d, hxy, by omega, hd, by rw [List.replicate_succ, List.cons_append, ← ht]⟩
      · rename_i hne
        simp only [List.length_cons] at h2
        have hd1 : distinctCount (b :: t') = 1 := by unfold distinctCount; omega
        obtain ⟨y, d, hd, ht⟩ := eq_replicate_of_distinctCount_one (b :: t') hinc.2 hd1
        have hby : b = y := by
          cases d with | zero => omega | succ d' => simp [List.replicate_succ] at ht; exact ht.1
        subst hby
        have hab : a < b := by have := hinc.1 b (by simp); omega
        exact ⟨a, b, 1, d, hab, by omega, hd, by rw [← ht]; rfl⟩

/-- Count of weakly increasing lists of positive naturals with sum `n` and `distinctCount = 2`
is at most `2 * n * n`. -/
theorem count_d2_le (n : Nat) (L : List (List Nat)) (hnd : L.Nodup)
    (hL : ∀ l ∈ L, l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, x ≥ 1) ∧ l.sum = n ∧ distinctCount l = 2) :
    L.length ≤ 2 * n * n := by
  -- Map each l = replicate c x ++ replicate d y to (c * x, x, y) ∈ range n × divList s × divList (n - s)
  let target := (List.range n).flatMap (fun s =>
    (divList s).flatMap (fun x => (divList (n - s)).map (fun y => (s, x, y))))
  have htarget_len : target.length ≤ 2 * n * n := by
    simp only [target, length_flatMap, List.length_map]
    have h1 : ((List.range n).map (fun s => ((divList s).map (fun _ => (divList (n - s)).length)).sum)).sum =
        ((List.range n).map (fun s => divCount s * divCount (n - s))).sum := by
      congr 1; apply List.map_congr_left; intro s _
      rw [sum_map_const, Nat.mul_comm]; rfl
    rw [h1]
    exact sum_divCount_mul_le n
  -- Define the key function on l: s = sum of copies of head, x = head, y = last
  let key : List Nat → Nat × Nat × Nat := fun l =>
    let x := l.headD 0
    let s := (l.filter (fun z => z == x)).sum
    let y := l.reverse.headD 0
    (s, x, y)
  have hkey_blocks : ∀ x y c d, x < y → c ≥ 1 → d ≥ 1 →
      key (List.replicate c x ++ List.replicate d y) = (c * x, x, y) := by
    intro x y c d hxy hc hd
    have hhd : (List.replicate c x ++ List.replicate d y).headD 0 = x := by
      cases c with | zero => omega | succ c' => rfl
    have hlast : (List.replicate c x ++ List.replicate d y).reverse.headD 0 = y := by
      rw [List.reverse_append, List.reverse_replicate]
      cases d with | zero => omega | succ d' => rfl
    have hfilt : (List.replicate c x ++ List.replicate d y).filter (fun z => z == x) = List.replicate c x := by
      rw [List.filter_append]
      have h1 : (List.replicate c x).filter (fun z => z == x) = List.replicate c x := by
        rw [List.filter_eq_self]; intro z hz; rw [List.mem_replicate] at hz; simp [hz.2]
      have h2 : (List.replicate d y).filter (fun z => z == x) = [] := by
        rw [List.filter_eq_nil_iff]; intro z hz; rw [List.mem_replicate] at hz; simp; omega
      rw [h1, h2, List.append_nil]
    have hsr : (List.replicate c x).sum = c * x := by
      induction c with
      | zero => simp
      | succ k _ih => simp [List.replicate_succ, Nat.add_mul]; omega
    simp only [key, hhd, hlast, hfilt, hsr]
  have hinj : ∀ l₁ ∈ L, ∀ l₂ ∈ L, key l₁ = key l₂ → l₁ = l₂ := by
    intro l₁ h₁ l₂ h₂ heq
    obtain ⟨x₁, y₁, c₁, d₁, hxy₁, hc₁, hd₁, rfl⟩ :=
      eq_two_blocks_of_distinctCount_two l₁ (hL l₁ h₁).1 (hL l₁ h₁).2.2.2
    obtain ⟨x₂, y₂, c₂, d₂, hxy₂, hc₂, hd₂, rfl⟩ :=
      eq_two_blocks_of_distinctCount_two l₂ (hL l₂ h₂).1 (hL l₂ h₂).2.2.2
    rw [hkey_blocks x₁ y₁ c₁ d₁ hxy₁ hc₁ hd₁, hkey_blocks x₂ y₂ c₂ d₂ hxy₂ hc₂ hd₂] at heq
    have hs : c₁ * x₁ = c₂ * x₂ := congrArg Prod.fst heq
    have hx : x₁ = x₂ := congrArg (fun p => p.2.1) heq
    have hy : y₁ = y₂ := congrArg (fun p => p.2.2) heq
    subst hx hy
    have hx_pos : 0 < x₁ := by
      have := (hL _ h₁).2.1 x₁ (List.mem_append.2 (Or.inl (List.mem_replicate.2 ⟨by omega, rfl⟩))); omega
    have hy_pos : 0 < y₁ := by omega
    have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right hx_pos hs
    have hsr : ∀ c x, (List.replicate c x).sum = c * x := by
      intro c x; induction c with | zero => simp | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
    have hsum1 := (hL _ h₁).2.2.1
    have hsum2 := (hL _ h₂).2.2.1
    rw [List.sum_append, hsr, hsr] at hsum1 hsum2
    have hdy : d₁ * y₁ = d₂ * y₁ := by omega
    have hd : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hy_pos hdy
    rw [hc, hd]
  have hmap_nd : (L.map key).Nodup := nodup_map_of_injOn hnd hinj
  have hsub : ∀ p ∈ L.map key, p ∈ target := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    obtain ⟨x, y, c, d, hxy, hc, hd, rfl⟩ :=
      eq_two_blocks_of_distinctCount_two l (hL l hl).1 (hL l hl).2.2.2
    rw [hkey_blocks x y c d hxy hc hd]
    have hsr : ∀ k z, (List.replicate k z).sum = k * z := by
      intro k z; induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih, Nat.add_mul]; omega
    have hsum := (hL _ hl).2.2.1
    rw [List.sum_append, hsr, hsr] at hsum
    have hx1 : x ≥ 1 := (hL _ hl).2.1 x (List.mem_append.2 (Or.inl (List.mem_replicate.2 ⟨by omega, rfl⟩)))
    have hcx_ge : c * x ≥ 1 := Nat.mul_pos hc hx1
    have hdy_ge : d * y ≥ 1 := Nat.mul_pos hd (by omega)
    simp only [target, List.mem_flatMap, List.mem_map, List.mem_range, mem_divList]
    refine ⟨c * x, by omega, x, ⟨hx1, ?_, Nat.mul_mod_left c x⟩, y, ⟨by omega, ?_, ?_⟩, rfl⟩
    · have : 1 * x ≤ c * x := Nat.mul_le_mul_right x hc; omega
    · have : 1 * y ≤ d * y := Nat.mul_le_mul_right y hd; omega
    · rw [show n - c * x = d * y by omega, Nat.mul_mod_left]
  have hle := length_le_of_nodup_subset hmap_nd hsub
  simp only [List.length_map] at hle
  exact Nat.le_trans hle htarget_len

end C10_3a
