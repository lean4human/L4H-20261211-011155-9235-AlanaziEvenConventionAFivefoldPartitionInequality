import Target
import Mathlib.Data.Multiset.Sort
import Conjecture10_3a.Defs

namespace ABridge

def rows {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

theorem rows_parts {n : ℕ} (p : Nat.Partition n) :
    (rows p : Multiset ℕ) = p.parts :=
  Multiset.sort_eq _ _

theorem rows_sorted {n : ℕ} (p : Nat.Partition n) :
    (rows p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem mem_rows {n x : ℕ} (p : Nat.Partition n) :
    x ∈ rows p ↔ x ∈ p.parts := by
  rw [← Multiset.mem_coe, rows_parts]

theorem strict_odd {n : ℕ} (p : Nat.Partition n) :
    ((rows p).filter fun x => x % 2 == 1).Pairwise (· > ·) ↔
    (p.parts.filter fun x => x % 2 = 1).Nodup := by
  have eq : (p.parts.filter fun x => x % 2 = 1) =
      (((rows p).filter fun x => x % 2 == 1) : Multiset ℕ) := by
    conv => lhs; rw [← rows_parts p, Multiset.filter_coe]
    have test : (fun x : ℕ => decide (x % 2 = 1)) = (fun x : ℕ => x % 2 == 1) := by
      funext x
      exact Bool.eq_iff_iff.mpr (by simp)
    rw [test]
  rw [eq, Multiset.coe_nodup, List.Nodup]
  constructor
  · exact fun h => h.imp (fun e => ne_of_gt e)
  · intro h
    exact (((rows_sorted p).filter _).and h).imp
      (fun e => lt_of_le_of_ne e.1 (Ne.symm e.2))

/-- Count by sorting each multiset once and forgetting the ordering in reverse. -/
theorem count (n : ℕ) (P : Nat.Partition n → Prop) (L : List (List ℕ))
    (hL : L.Nodup)
    (valid : ∀ l ∈ L, l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≥ 1) ∧ l.sum = n)
    (spec : ∀ p : Nat.Partition n, rows p ∈ L ↔ P p) :
    Nat.card {p : Nat.Partition n // P p} = L.length := by
  let f : {p : Nat.Partition n // P p} → ↥L.toFinset :=
    fun p => ⟨rows p.val, List.mem_toFinset.mpr ((spec p.val).mpr p.property)⟩
  have inj : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply Nat.Partition.ext
    have he : rows p.val = rows q.val := congrArg Subtype.val eq
    rw [← rows_parts, ← rows_parts q.val, he]
  have surj : Function.Surjective f := by
    rintro ⟨l,hl⟩
    have hl' := List.mem_toFinset.mp hl
    obtain ⟨hord,hpos,hs⟩ := valid l hl'
    let p : Nat.Partition n :=
      ⟨(l : Multiset ℕ), fun {_} hx => hpos _ (Multiset.mem_coe.mp hx),
        by rw [Multiset.sum_coe, hs]⟩
    have same : rows p = l :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => le_antisymm h' h)
        (rows_sorted p) hord (Multiset.coe_eq_coe.mp (rows_parts p))
    have hp : P p := (spec p).mp (same.symm ▸ hl')
    exact ⟨⟨p,hp⟩, Subtype.ext same⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup hL]



theorem rows_partition {n : ℕ} (p : Nat.Partition n) : IsPartition n (rows p) := by
  refine ⟨rows_sorted p, fun _ hx => p.parts_pos ((mem_rows p).mp hx), ?_⟩
  rw [← Multiset.sum_coe, rows_parts, p.parts_sum]

theorem exclude_one {n : ℕ} (p : Nat.Partition n) :
    (∀ x ∈ rows p, x ≥ 2) ↔ 1 ∉ p.parts := by
  simp only [mem_rows]
  constructor
  · intro h hh
    have := h 1 hh
    omega
  · intro h x hx
    have := p.parts_pos hx
    have hn : x ≠ 1 := by rintro rfl; contradiction
    omega

theorem count_even (n : ℕ) :
    Nat.card {p : Nat.Partition n //
      (1 ∉ p.parts) ∧
      (p.parts.filter (fun a => a % 2 = 1)).Nodup ∧
      (∀ a ∈ p.parts, ∀ b ∈ p.parts, a % 2 = 0 → b % 2 = 1 → a < b)} =
      (Q_eu_od_list n).length := by
  apply count _ _ _ (nodup_Q_eu_od_list n)
  · exact fun l h => (mem_Q_eu_od_list.mp h).1
  intro p
  rw [mem_Q_eu_od_list, IsQ_eu_od, and_iff_right (rows_partition p),
    strict_odd, exclude_one]
  simp only [mem_rows]
  constructor
  · exact fun ⟨hp,hd,h⟩ => ⟨hp,hd, fun e he o ho pe po => h o ho po e he pe⟩
  · exact fun ⟨hp,hd,h⟩ => ⟨hp,hd, fun o ho po e he pe => h e he o ho pe po⟩

theorem count_odd (n : ℕ) :
    Nat.card {p : Nat.Partition n //
      (1 ∉ p.parts) ∧
      (p.parts.filter (fun a => a % 2 = 1)).Nodup ∧
      (∃ a ∈ p.parts, a % 2 = 1) ∧
      (∀ a ∈ p.parts, ∀ b ∈ p.parts, a % 2 = 1 → b % 2 = 0 → a < b)} =
      (Q_od_eu_A_list n).length := by
  apply count _ _ _ (nodup_Q_od_eu_A_list n)
  · exact fun l h => (mem_Q_od_eu_A_list.mp h).1
  intro p
  rw [mem_Q_od_eu_A_list, IsQ_od_eu_A, and_iff_right (rows_partition p),
    strict_odd, exclude_one]
  simp only [mem_rows]
  constructor
  · exact fun ⟨hp,hd,h,hex⟩ => ⟨hp,hd,hex, fun o ho e he po pe => h e he pe o ho po⟩
  · exact fun ⟨hp,hd,hex,h⟩ => ⟨hp,hd, fun e he pe o ho po => h o ho e he po pe, hex⟩

end ABridge
