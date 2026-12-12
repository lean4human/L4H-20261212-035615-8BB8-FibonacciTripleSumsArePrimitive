import Target
import Mathlib

open scoped BigOperators

abbrev weight (j : ℕ) := Nat.fib (j + 1)

def isPartition (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ j ∈ s, 1 ≤ j) ∧ (∑ j ∈ s, weight j) = n

abbrev Partitions (n : ℕ) := {s : Finset ℕ // isPartition n s}

noncomputable def partitionCount (n : ℕ) : ℕ := Nat.card (Partitions n)

theorem index_le_weight (j : ℕ) : j ≤ weight j := by
  have h := Nat.le_fib_add_one (j + 1)
  unfold weight
  omega

theorem partition_index_bound {n j : ℕ} {s : Finset ℕ}
    (hs : isPartition n s) (hj : j ∈ s) : weight j ≤ n := by
  rw [← hs.2]
  exact Finset.single_le_sum (fun k _ => Nat.zero_le (weight k)) hj

instance finitePartitions (n : ℕ) : Finite (Partitions n) := by
  let represent : Partitions n → ((Finset.Icc 1 n).powerset : Finset (Finset ℕ)) :=
    fun s => ⟨s.1, Finset.mem_powerset.mpr fun j hj =>
      Finset.mem_Icc.mpr ⟨s.2.1 j hj, (index_le_weight j).trans (partition_index_bound s.2 hj)⟩⟩
  exact Finite.of_injective represent fun a b h =>
    Subtype.ext (congrArg (fun x : ↑((Finset.Icc 1 n).powerset) => x.val) h)

theorem sum_weights (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, weight j) + 2 = weight (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h, Finset.sum_insert (by simp)]
    change weight (m + 1) + (∑ j ∈ Finset.Icc 1 m, weight j) + 2 =
      weight (m + 1 + 2)
    rw [add_assoc, ih]
    have hf : weight (m + 1 + 2) = weight (m + 1) + weight (m + 2) := by
      change Nat.fib ((m + 2) + 2) = Nat.fib (m + 2) + Nat.fib ((m + 2) + 1)
      exact Nat.fib_add_two
    exact hf.symm

theorem partition_indices_lt {n m : ℕ} {s : Finset ℕ} (hs : isPartition n s)
    (hn : n < weight m) : s ⊆ Finset.Icc 1 (m - 1) := by
  intro j hj
  apply Finset.mem_Icc.mpr
  refine ⟨hs.1 j hj, ?_⟩
  by_contra! h
  have hjm : m ≤ j := by omega
  have hw : weight m ≤ weight j := Nat.fib_mono (by omega)
  exact (not_le_of_gt hn) (hw.trans (partition_index_bound hs hj))

theorem sum_complement {m : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 m) :
    (∑ j ∈ (Finset.Icc 1 m) \ s, weight j) + (∑ j ∈ s, weight j) + 2 =
      weight (m + 2) := by
  rw [Finset.sum_sdiff hs]
  exact sum_weights m

theorem partitionCount_zero : partitionCount 0 = 1 := by
  have : Unique (Partitions 0) := {
    default := ⟨∅, by simp [isPartition]⟩
    uniq := fun s => Subtype.ext (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have h1 := s.2.1 j hj
      have h2 := index_le_weight j
      have h3 := partition_index_bound s.2 hj
      omega)
  }
  simp [partitionCount]


noncomputable def includeLargest (m t : ℕ) (ht : t < weight (m + 1)) :
    {s : Partitions (weight (m + 2) + t) // m + 2 ∈ s.1} ≃ Partitions t where
  toFun s := ⟨s.1.1.erase (m + 2), by
    refine ⟨fun j hj => s.1.2.1 j (Finset.mem_of_mem_erase hj), ?_⟩
    have h := Finset.sum_erase_add _ weight s.2
    rw [s.1.2.2] at h
    omega⟩
  invFun s := ⟨⟨insert (m + 2) s.1, by
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · omega
      · exact s.2.1 j hj
    · have hn : m + 2 ∉ s.1 := fun h =>
        (not_le_of_gt ht) ((Nat.fib_le_fib_succ (n := m + 2)).trans
          (partition_index_bound s.2 h))
      rw [Finset.sum_insert hn, s.2.2]⟩, Finset.mem_insert_self ..⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.insert_erase s.2
  right_inv s := by
    apply Subtype.ext
    have hn : m + 2 ∉ s.1 := fun h =>
      (not_le_of_gt ht) ((Nat.fib_le_fib_succ (n := m + 2)).trans
        (partition_index_bound s.2 h))
    exact Finset.erase_insert hn

theorem weight_step (m : ℕ) : weight (m + 3) = weight (m + 1) + weight (m + 2) := by
  exact Nat.fib_add_two

theorem excluded_subset (m t : ℕ) (ht : t < weight (m + 1))
    (s : Partitions (weight (m + 2) + t)) (hn : m + 2 ∉ s.1) :
    s.1 ⊆ Finset.Icc 1 (m + 1) := by
  intro j hj
  have hlt : weight (m + 2) + t < weight (m + 3) := by
    rw [weight_step]
    omega
  have hj' := Finset.mem_Icc.mp (partition_indices_lt s.2 hlt hj)
  refine Finset.mem_Icc.mpr ⟨hj'.1, ?_⟩
  have hne : j ≠ m + 2 := fun eq => hn (eq ▸ hj)
  omega

noncomputable def excludeLargest (m t : ℕ) (ht : t < weight (m + 1))
    (hvalid : t + 2 ≤ weight (m + 1)) :
    {s : Partitions (weight (m + 2) + t) // m + 2 ∉ s.1} ≃
      Partitions (weight (m + 1) - 2 - t) where
  toFun s := ⟨Finset.Icc 1 (m + 1) \ s.1.1, by
    refine ⟨fun j hj => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1, ?_⟩
    have h := sum_complement (excluded_subset m t ht s.1 s.2)
    rw [s.1.2.2, weight_step] at h
    omega⟩
  invFun s := ⟨⟨Finset.Icc 1 (m + 1) \ s.1, by
    refine ⟨fun j hj => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1, ?_⟩
    have hsmall : weight (m + 1) - 2 - t < weight (m + 2) := by
      have hmono : weight (m + 1) ≤ weight (m + 2) := Nat.fib_le_fib_succ
      omega
    have hsub : s.1 ⊆ Finset.Icc 1 (m + 1) := by
      simpa using partition_indices_lt s.2 hsmall
    have h := sum_complement hsub
    rw [s.2.2, weight_step] at h
    omega⟩, fun h => by
      have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp h).1).2
      omega⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self (excluded_subset m t ht s.1 s.2)
  right_inv s := by
    apply Subtype.ext
    apply Finset.sdiff_sdiff_eq_self
    have hsmall : weight (m + 1) - 2 - t < weight (m + 2) := by
      have hmono : weight (m + 1) ≤ weight (m + 2) := Nat.fib_le_fib_succ
      omega
    simpa using partition_indices_lt s.2 hsmall

theorem partitionCount_recurrence (m t : ℕ) (ht : t < weight (m + 1)) :
    partitionCount (weight (m + 2) + t) = partitionCount t +
      if t + 2 ≤ weight (m + 1) then partitionCount (weight (m + 1) - 2 - t) else 0 := by
  unfold partitionCount
  rw [← Nat.card_congr (Equiv.sumCompl (fun s : Partitions (weight (m + 2) + t) =>
    m + 2 ∈ s.1)), Nat.card_sum, Nat.card_congr (includeLargest m t ht)]
  congr 1
  split
  · exact Nat.card_congr (excludeLargest m t ht ‹_›)
  · apply Nat.card_eq_zero.mpr
    left
    constructor
    intro p
    have h := sum_complement (excluded_subset m t ht p.1 p.2)
    rw [p.1.2.2, weight_step] at h
    omega



theorem partitionCount_one : partitionCount 1 = 1 := by
  have h : isPartition 1 {1} := by norm_num [isPartition]
  have : Unique (Partitions 1) := {
    default := ⟨{1}, h⟩
    uniq := fun s => by
      apply Subtype.ext
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        exact le_antisymm ((index_le_weight j).trans (partition_index_bound s.2 hj))
          (s.2.1 j hj)
      · rintro rfl
        by_contra hn
        have hempty : s.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => by
          have hj₁ := s.2.1 j hj
          have hj₂ := (index_le_weight j).trans (partition_index_bound s.2 hj)
          have : j = 1 := by omega
          exact hn (this ▸ hj))
        have hw := s.2.2
        simp [hempty] at hw
  }
  simp [partitionCount]

theorem partitionCount_before_weight (m : ℕ) :
    partitionCount (weight (m + 1) - 1) = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => exact partitionCount_zero
  | one => exact partitionCount_one
  | more m ih ih' =>
    have hp : 0 < weight (m + 1) := Nat.fib_pos.mpr (by omega)
    have hs : weight (m + 2) + (weight (m + 1) - 1) = weight (m + 2 + 1) - 1 := by
      rw [show m + 2 + 1 = m + 3 by omega, weight_step]
      omega
    rw [← hs, partitionCount_recurrence m (weight (m + 1) - 1) (by omega),
      ite_eq_right (by omega), add_zero]
    exact ih

theorem partitionCount_reflect (m n : ℕ)
    (hn : n < weight (m + 1)) (ho : weight (m + 2) - 2 - n < weight (m + 1))
    (hs : n + 2 ≤ weight (m + 2)) :
    partitionCount n = partitionCount (weight (m + 2) - 2 - n) := by
  have input (x : Partitions n) : x.1 ⊆ Finset.Icc 1 m := by
    simpa using partition_indices_lt x.2 hn
  have output (x : Partitions (weight (m + 2) - 2 - n)) : x.1 ⊆ Finset.Icc 1 m := by
    simpa using partition_indices_lt x.2 ho
  exact Nat.card_congr {
    toFun := fun x => ⟨Finset.Icc 1 m \ x.1, by
      refine ⟨fun j hj => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1, ?_⟩
      have h := sum_complement (input x)
      rw [x.2.2] at h
      omega⟩
    invFun := fun x => ⟨Finset.Icc 1 m \ x.1, by
      refine ⟨fun j hj => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1, ?_⟩
      have h := sum_complement (output x)
      rw [x.2.2] at h
      omega⟩
    left_inv := fun x => Subtype.ext (Finset.sdiff_sdiff_eq_self (input x))
    right_inv := fun x => Subtype.ext (Finset.sdiff_sdiff_eq_self (output x))
  }



noncomputable def pairCounts (m t : ℕ) : ℕ × ℕ :=
  (partitionCount t, partitionCount (weight m - 2 - t))

theorem pairCounts_swap (m t : ℕ) (ht : t + 2 ≤ weight m) :
    pairCounts m (weight m - 2 - t) = (pairCounts m t).swap := by
  unfold pairCounts
  rw [show weight m - 2 - (weight m - 2 - t) = t by omega]
  rfl

theorem pairCounts_left (m t : ℕ) (ht : t + 2 ≤ weight (m + 2)) :
    pairCounts (m + 4) t =
      ((pairCounts (m + 2) t).1, (pairCounts (m + 2) t).1 + (pairCounts (m + 2) t).2) := by
  have hstep : weight (m + 4) = weight (m + 2) + weight (m + 3) := weight_step (m + 1)
  have hsplit : weight (m + 4) - 2 - t =
      weight (m + 3) + (weight (m + 2) - 2 - t) := by omega
  unfold pairCounts
  simp only [hsplit]
  rw [partitionCount_recurrence (m + 1) (weight (m + 2) - 2 - t) (by
    change weight (m + 2) - 2 - t < weight (m + 2)
    omega), ite_eq_left (by
    change weight (m + 2) - 2 - t + 2 ≤ weight (m + 2)
    omega)]
  rw [show weight (m + 1 + 1) - 2 - (weight (m + 2) - 2 - t) = t by
    change weight (m + 2) - 2 - (weight (m + 2) - 2 - t) = t
    omega]
  exact congrArg (fun k => (partitionCount t, k)) (Nat.add_comm ..)

theorem pairCounts_right (m t : ℕ) (ht : t + 2 ≤ weight (m + 2)) :
    pairCounts (m + 4) (weight (m + 3) + t) =
      ((pairCounts (m + 2) t).1 + (pairCounts (m + 2) t).2, (pairCounts (m + 2) t).2) := by
  have hstep : weight (m + 4) = weight (m + 2) + weight (m + 3) := weight_step (m + 1)
  unfold pairCounts
  simp only
  rw [show weight (m + 4) - 2 - (weight (m + 3) + t) = weight (m + 2) - 2 - t by omega]
  rw [partitionCount_recurrence (m + 1) t (by
    change t < weight (m + 2)
    omega), ite_eq_left ht]

theorem pairCounts_middle (m t : ℕ) (ht : t + 2 ≤ weight (m + 1)) :
    pairCounts (m + 4) (weight (m + 2) + t) =
      ((pairCounts (m + 1) t).1 + (pairCounts (m + 1) t).2,
        (pairCounts (m + 1) t).1 + (pairCounts (m + 1) t).2) := by
  have h1 := weight_step m
  have h2 : weight (m + 4) = weight (m + 2) + weight (m + 3) := weight_step (m + 1)
  have hpos : 0 < weight (m + 2) := Nat.fib_pos.mpr (by omega)
  have he := partitionCount_reflect (m + 2) (weight (m + 2) + t) (by
    change weight (m + 2) + t < weight (m + 3)
    omega) (by
    change weight (m + 4) - 2 - (weight (m + 2) + t) < weight (m + 3)
    omega) (by
    change weight (m + 2) + t + 2 ≤ weight (m + 4)
    omega)
  unfold pairCounts
  simp only
  change partitionCount (weight (m + 2) + t) = _ at he
  rw [← he, partitionCount_recurrence m t (by omega), ite_eq_left ht]

theorem pairCounts_endpoints (m : ℕ) :
    pairCounts (m + 4) (weight (m + 2) - 1) = (1, 1) ∧
      pairCounts (m + 4) (weight (m + 3) - 1) = (1, 1) := by
  have hstep : weight (m + 4) = weight (m + 2) + weight (m + 3) := weight_step (m + 1)
  have h1 : 0 < weight (m + 2) := Nat.fib_pos.mpr (by omega)
  have h2 : 0 < weight (m + 3) := Nat.fib_pos.mpr (by omega)
  have fa : weight (m + 4) - 2 - (weight (m + 2) - 1) = weight (m + 3) - 1 := by omega
  have fb : weight (m + 4) - 2 - (weight (m + 3) - 1) = weight (m + 2) - 1 := by omega
  simp [pairCounts, fa, fb, partitionCount_before_weight]



def boundedCount : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | 1, n => if n ≤ 1 then 1 else 0
  | m + 2, n =>
    if n < weight (m + 2) then boundedCount (m + 1) n
    else
      let t := n - weight (m + 2)
      boundedCount (m + 1) t +
        if t + 2 ≤ weight (m + 1) then boundedCount (m + 1) (weight (m + 1) - 2 - t) else 0

theorem partitionCount_bounded (m n : ℕ) (h : n < weight (m + 1)) :
    partitionCount n = boundedCount m n := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero =>
    have hbound : weight (0 + 1) = 1 := by decide
    have he : n = 0 := by omega
    rw [he, partitionCount_zero]
    decide
  | one =>
    have hbound : weight (1 + 1) = 2 := by decide
    interval_cases n
    · rw [partitionCount_zero]
      decide
    · rw [partitionCount_one]
      decide
  | more m _ ih =>
    unfold boundedCount
    split
    · exact ih n ‹_›
    · let t := n - weight (m + 2)
      have he : n = weight (m + 2) + t := by omega
      have hsum := weight_step m
      have ht : t < weight (m + 1) := by
        change n < weight (m + 3) at h
        omega
      have hw : weight (m + 1) ≤ weight (m + 2) := Nat.fib_le_fib_succ
      conv_lhs => rw [he, partitionCount_recurrence m t ht]
      change _ = boundedCount (m + 1) t + _
      rw [ih t (by change t < weight (m + 2); omega)]
      congr 1
      split
      · exact ih _ (by change weight (m + 1) - 2 - t < weight (m + 2); omega)
      · rfl

def boundedPair (m t : ℕ) : ℕ × ℕ :=
  (boundedCount (m - 1) t, boundedCount (m - 1) (weight m - 2 - t))


theorem pairCounts_bounded (m t : ℕ) (ht : t + 2 ≤ weight m) (hm : 0 < m) :
    pairCounts m t = boundedPair m t := by
  have hr : m - 1 + 1 = m := by omega
  unfold pairCounts boundedPair
  rw [partitionCount_bounded (m - 1) t (by rw [hr]; omega),
    partitionCount_bounded (m - 1) (weight m - 2 - t) (by rw [hr]; omega)]

def coordLE (x y : ℕ × ℕ) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2
  deriving Decidable

def evenBound (s : ℕ) (p : ℕ × ℕ) : Prop :=
  coordLE p (weight s, weight (s - 1)) ∨
    coordLE p (weight (s - 1), weight s) ∨
    coordLE p (2 * weight (s - 2), 2 * weight (s - 2))
  deriving Decidable

def oddBound (s : ℕ) (p : ℕ × ℕ) : Prop :=
  coordLE p (2 * weight (s - 1), 2 * weight (s - 2)) ∨
    coordLE p (2 * weight (s - 2), 2 * weight (s - 1)) ∨
    coordLE p (weight s, weight s)
  deriving Decidable

theorem pair_small_fixed :
    (∀ t : Fin (weight 7 - 1), oddBound 3 (boundedPair 7 t)) ∧
    (∀ t : Fin (weight 8 - 1), evenBound 4 (boundedPair 8 t)) ∧
    (∀ t : Fin (weight 9 - 1), oddBound 4 (boundedPair 9 t)) := by
  decide +kernel



theorem pairCounts_cases (m t : ℕ) (ht : t + 2 ≤ weight (m + 4)) :
    (t + 2 ≤ weight (m + 2) ∧
      pairCounts (m + 4) t =
        ((pairCounts (m + 2) t).1, (pairCounts (m + 2) t).1 + (pairCounts (m + 2) t).2)) ∨
    (t = weight (m + 2) - 1 ∧ pairCounts (m + 4) t = (1, 1)) ∨
    (∃ u, t = weight (m + 2) + u ∧ u + 2 ≤ weight (m + 1) ∧
      pairCounts (m + 4) t =
        ((pairCounts (m + 1) u).1 + (pairCounts (m + 1) u).2,
          (pairCounts (m + 1) u).1 + (pairCounts (m + 1) u).2)) ∨
    (t = weight (m + 3) - 1 ∧ pairCounts (m + 4) t = (1, 1)) ∨
    (∃ u, t = weight (m + 3) + u ∧ u + 2 ≤ weight (m + 2) ∧
      pairCounts (m + 4) t =
        ((pairCounts (m + 2) u).1 + (pairCounts (m + 2) u).2, (pairCounts (m + 2) u).2)) := by
  have h1 := weight_step m
  have h2 : weight (m + 4) = weight (m + 2) + weight (m + 3) := weight_step (m + 1)
  by_cases hleft : t + 2 ≤ weight (m + 2)
  · exact Or.inl ⟨hleft, pairCounts_left m t hleft⟩
  right
  by_cases ha : t = weight (m + 2) - 1
  · exact Or.inl ⟨ha, ha ▸ (pairCounts_endpoints m).1⟩
  right
  by_cases hmiddle : t + 2 ≤ weight (m + 3)
  · let u := t - weight (m + 2)
    have he : t = weight (m + 2) + u := by dsimp [u]; omega
    have hu : u + 2 ≤ weight (m + 1) := by omega
    exact Or.inl ⟨u, he, hu, he ▸ pairCounts_middle m u hu⟩
  right
  by_cases hb : t = weight (m + 3) - 1
  · exact Or.inl ⟨hb, hb ▸ (pairCounts_endpoints m).2⟩
  right
  let u := t - weight (m + 3)
  have he : t = weight (m + 3) + u := by dsimp [u]; omega
  have hu : u + 2 ≤ weight (m + 2) := by omega
  exact ⟨u, he, hu, he ▸ pairCounts_right m u hu⟩



theorem weight_next_le_twice (n : ℕ) : weight (n + 1) ≤ 2 * weight n := by
  cases n with
  | zero => decide
  | succ n =>
    change weight (n + 2) ≤ 2 * weight (n + 1)
    have h : weight (n + 2) = weight n + weight (n + 1) := Nat.fib_add_two
    have hm : weight n ≤ weight (n + 1) := Nat.fib_le_fib_succ
    omega

theorem weight_four_le_three_steps (n : ℕ) : 4 * weight (n + 1) ≤ weight (n + 4) := by
  have a := weight_step (n + 1)
  have b := weight_step n
  have c : weight (n + 2) = weight n + weight (n + 1) := Nat.fib_add_two
  have d := weight_next_le_twice n
  change weight (n + 4) = weight (n + 2) + weight (n + 3) at a
  omega

theorem evenBound_swap {s : ℕ} {p : ℕ × ℕ} (h : evenBound s p) : evenBound s p.swap := by
  unfold evenBound coordLE at *
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

theorem oddBound_swap {s : ℕ} {p : ℕ × ℕ} (h : oddBound s p) : oddBound s p.swap := by
  unfold oddBound coordLE at *
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

theorem evenBound_sum (k : ℕ) {p : ℕ × ℕ} (h : evenBound (k + 4) p) :
    p.1 + p.2 ≤ weight (k + 5) := by
  unfold evenBound coordLE at h
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega] at h
  have hrec : weight (k + 5) = weight (k + 3) + weight (k + 4) := weight_step (k + 2)
  have hfour : 4 * weight (k + 2) ≤ weight (k + 5) := weight_four_le_three_steps (k + 1)
  rcases h with h | h | h <;> omega

theorem oddBound_sum (k : ℕ) {p : ℕ × ℕ} (h : oddBound (k + 3) p) :
    p.1 + p.2 ≤ 2 * weight (k + 3) := by
  unfold oddBound coordLE at h
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at h
  have hrec : weight (k + 3) = weight (k + 1) + weight (k + 2) := weight_step k
  rcases h with h | h | h <;> omega

theorem evenBound_left (k : ℕ) (p : ℕ × ℕ) (h : evenBound (k + 4) p) :
    evenBound (k + 5) (p.1, p.1 + p.2) := by
  apply Or.inr ∘ Or.inl
  unfold evenBound coordLE at h
  unfold coordLE
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega] at h
  simp only [show k + 5 - 1 = k + 4 by omega]
  have hreca : weight (k + 5) = weight (k + 3) + weight (k + 4) := weight_step (k + 2)
  have hfour : 4 * weight (k + 2) ≤ weight (k + 5) := weight_four_le_three_steps (k + 1)
  have htwice : 2 * weight (k + 2) ≤ weight (k + 4) := by
    have hrec : weight (k + 4) = weight (k + 2) + weight (k + 3) := weight_step (k + 1)
    have hm : weight (k + 2) ≤ weight (k + 3) := Nat.fib_le_fib_succ
    omega
  have hm : weight (k + 3) ≤ weight (k + 4) := Nat.fib_le_fib_succ
  rcases h with h | h | h <;> omega

theorem oddBound_left (k : ℕ) (p : ℕ × ℕ) (h : oddBound (k + 3) p) :
    oddBound (k + 4) (p.1, p.1 + p.2) := by
  apply Or.inr ∘ Or.inl
  unfold oddBound coordLE at h
  unfold coordLE
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at h
  simp only [show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 2 = k + 2 by omega]
  have hrec : weight (k + 3) = weight (k + 1) + weight (k + 2) := weight_step k
  have hm : weight (k + 1) ≤ weight (k + 2) := Nat.fib_le_fib_succ
  have htwice : weight (k + 3) ≤ 2 * weight (k + 2) := weight_next_le_twice (k + 2)
  rcases h with h | h | h <;> omega



def HasEvenBound (s : ℕ) : Prop :=
  ∀ t, t + 2 ≤ weight (2 * s) → evenBound s (pairCounts (2 * s) t)

def HasOddBound (s : ℕ) : Prop :=
  ∀ t, t + 2 ≤ weight (2 * s + 1) → oddBound s (pairCounts (2 * s + 1) t)

theorem evenBound_one (s : ℕ) : evenBound s (1, 1) := by
  apply Or.inl
  exact ⟨Nat.fib_pos.mpr (by omega), Nat.fib_pos.mpr (by omega)⟩

theorem oddBound_one (s : ℕ) : oddBound s (1, 1) := by
  apply Or.inr ∘ Or.inr
  exact ⟨Nat.fib_pos.mpr (by omega), Nat.fib_pos.mpr (by omega)⟩

theorem evenBound_next (k : ℕ) (hl : HasEvenBound (k + 4)) (hm : HasOddBound (k + 3)) :
    HasEvenBound (k + 5) := by
  intro t ht
  have cases := pairCounts_cases (2 * k + 6) t (by
    rwa [show 2 * k + 6 + 4 = 2 * (k + 5) by omega])
  simp only [show 2 * k + 6 + 4 = 2 * (k + 5) by omega,
    show 2 * k + 6 + 2 = 2 * (k + 4) by omega,
    show 2 * k + 6 + 1 = 2 * (k + 3) + 1 by omega] at cases
  rcases cases with ⟨hu, he⟩ | ⟨_, he⟩ | ⟨u, _, hu, he⟩ | ⟨_, he⟩ | ⟨u, _, hu, he⟩
  · rw [he]
    exact evenBound_left k _ (hl t hu)
  · rw [he]
    exact evenBound_one _
  · rw [he]
    apply Or.inr ∘ Or.inr
    have h := oddBound_sum k (hm u hu)
    unfold coordLE
    rw [show k + 5 - 2 = k + 3 by omega]
    exact ⟨h, h⟩
  · rw [he]
    exact evenBound_one _
  · rw [he]
    have h := evenBound_swap (evenBound_left k _ (evenBound_swap (hl u hu)))
    simpa only [Prod.swap, Nat.add_comm] using h

theorem oddBound_next (k : ℕ) (hl : HasOddBound (k + 4)) (hm : HasEvenBound (k + 4)) :
    HasOddBound (k + 5) := by
  intro t ht
  have cases := pairCounts_cases (2 * k + 7) t (by
    rwa [show 2 * k + 7 + 4 = 2 * (k + 5) + 1 by omega])
  simp only [show 2 * k + 7 + 4 = 2 * (k + 5) + 1 by omega,
    show 2 * k + 7 + 2 = 2 * (k + 4) + 1 by omega,
    show 2 * k + 7 + 1 = 2 * (k + 4) by omega] at cases
  rcases cases with ⟨hu, he⟩ | ⟨_, he⟩ | ⟨u, _, hu, he⟩ | ⟨_, he⟩ | ⟨u, _, hu, he⟩
  · rw [he]
    exact oddBound_left (k + 1) _ (hl t hu)
  · rw [he]
    exact oddBound_one _
  · rw [he]
    apply Or.inr ∘ Or.inr
    have h := evenBound_sum k (hm u hu)
    exact ⟨h, h⟩
  · rw [he]
    exact oddBound_one _
  · rw [he]
    have h := oddBound_swap (oddBound_left (k + 1) _ (oddBound_swap (hl u hu)))
    simpa only [Prod.swap, Nat.add_comm] using h

theorem pair_global_bounds (k : ℕ) :
    HasEvenBound (k + 4) ∧ HasOddBound (k + 3) ∧ HasOddBound (k + 4) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      change t + 2 ≤ weight 8 at ht
      rw [pairCounts_bounded 8 t ht (by decide)]
      exact pair_small_fixed.2.1 ⟨t, by omega⟩
    · intro t ht
      change t + 2 ≤ weight 7 at ht
      rw [pairCounts_bounded 7 t ht (by decide)]
      exact pair_small_fixed.1 ⟨t, by omega⟩
    · intro t ht
      change t + 2 ≤ weight 9 at ht
      rw [pairCounts_bounded 9 t ht (by decide)]
      exact pair_small_fixed.2.2 ⟨t, by omega⟩
  | succ k ih =>
    exact ⟨evenBound_next k ih.1 ih.2.1, ih.2.2, oddBound_next k ih.2.2 ih.1⟩



theorem pair_terminal_table :
    boundedPair 8 3 = (2, 5) ∧
    (∀ t : Fin 3, coordLE (boundedPair 8 t) (1, 4)) ∧
    boundedPair 10 29 = (5, 7) ∧
    (∀ t : Fin 29,
      let p := boundedPair 10 t
      (coordLE p (5, 7) ∧ p ≠ (5, 7)) ∨ p = (3, 8) ∨ p = (4, 8) ∨ p = (5, 8)) := by
  decide +kernel

def targetWeight (d : ℕ) : ℕ := 2 * weight (d + 1) + Nat.fib d

theorem targetWeight_step (d : ℕ) :
    targetWeight (d + 2) = targetWeight d + targetWeight (d + 1) := by
  unfold targetWeight
  have h := weight_step d
  have hf : Nat.fib (d + 2) = Nat.fib d + Nat.fib (d + 1) := Nat.fib_add_two
  change 2 * weight (d + 3) + Nat.fib (d + 2) =
    2 * weight (d + 1) + Nat.fib d + (2 * weight (d + 2) + Nat.fib (d + 1))
  omega

theorem targetWeight_invariant (d u v : ℕ) :
    u * targetWeight (d + 2) + v * targetWeight (d + 3) =
      (u + v) * targetWeight d + (u + 2 * v) * targetWeight (d + 1) := by
  have h : targetWeight (d + 3) = targetWeight (d + 1) + targetWeight (d + 2) :=
    targetWeight_step (d + 1)
  rw [h, targetWeight_step d]
  ring

def weightPair (p : ℕ × ℕ) (u v : ℕ) : ℕ := u * p.1 + v * p.2

theorem weightPair_le {p q : ℕ × ℕ} (h : coordLE p q) (u v : ℕ) :
    weightPair p u v ≤ weightPair q u v := by
  exact Nat.add_le_add (Nat.mul_le_mul_left u h.1) (Nat.mul_le_mul_left v h.2)

theorem weightPair_lt {p q : ℕ × ℕ} (h : coordLE p q) (hne : p ≠ q)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : weightPair p u v < weightPair q u v := by
  by_cases h₁ : p.1 = q.1
  · have h₂ : p.2 < q.2 := lt_of_le_of_ne h.2 (fun e => hne (Prod.ext h₁ e))
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left u h.1) (Nat.mul_lt_mul_of_pos_left h₂ hv)
  · have h₁' : p.1 < q.1 := lt_of_le_of_ne h.1 h₁
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁' hu) (Nat.mul_le_mul_left v h.2)

theorem earliest_odd_terminal (u v : ℕ) (hu : 0 < u) (_hv : 0 < v) :
    weightPair (pairCounts 8 3) u v = u * targetWeight 0 + v * targetWeight 1 ∧
    ∀ t < 3, weightPair (pairCounts 8 t) u v ≠ u * targetWeight 0 + v * targetWeight 1 := by
  have h0 : targetWeight 0 = 2 := by decide
  have h1 : targetWeight 1 = 5 := by decide
  rw [h0, h1]
  constructor
  · rw [pairCounts_bounded 8 3 (by decide) (by decide), pair_terminal_table.1]
    rfl
  · intro t ht
    have hf : t + 2 ≤ weight 8 := by
      have : weight 8 = 34 := by decide
      omega
    rw [pairCounts_bounded 8 t hf (by decide)]
    have h := weightPair_le (pair_terminal_table.2.1 ⟨t, ht⟩) u v
    change weightPair (boundedPair 8 t) u v ≤ u * 1 + v * 4 at h
    omega

theorem earliest_even_terminal (u v : ℕ) (hu : 0 < u) (huv : u < v) (hv : v < 2 * u) :
    weightPair (pairCounts 10 29) u v = u * targetWeight 1 + v * targetWeight 2 ∧
    ∀ t < 29, weightPair (pairCounts 10 t) u v ≠ u * targetWeight 1 + v * targetWeight 2 := by
  have h1 : targetWeight 1 = 5 := by decide
  have h2 : targetWeight 2 = 7 := by decide
  rw [h1, h2]
  constructor
  · rw [pairCounts_bounded 10 29 (by decide) (by decide), pair_terminal_table.2.2.1]
    rfl
  · intro t ht
    have hf : t + 2 ≤ weight 10 := by
      have : weight 10 = 89 := by decide
      omega
    rw [pairCounts_bounded 10 t hf (by decide)]
    rcases pair_terminal_table.2.2.2 ⟨t, ht⟩ with ⟨hb, hn⟩ | he | he | he
    · exact ne_of_lt (weightPair_lt hb hn hu (by omega))
    · rw [he]
      simp only [weightPair]
      omega
    · rw [he]
      simp only [weightPair]
      omega
    · rw [he]
      simp only [weightPair]
      omega



private theorem earlierBranchArithmetic (a b c d e u v : ℤ)
    (hc : c = a + b) (hd : d = b + c) (he : e = c + d)
    (hb : 0 < b) (hab : a ≤ b) (hba : b ≤ 2 * a)
    (hu : 0 < u) (hv : 0 ≤ v) (hvu : v < 2 * u) :
    let target := u * (2 * d + b) + v * (2 * e + c)
    (u + 2 * v) * e + v * d < target ∧
      (u + 2 * v) * (2 * c) + v * (2 * c) < target ∧
      (u + 2 * v) * (2 * d) < target := by
  dsimp
  have corner : u * (2 * d + b) + v * (2 * e + c) -
      ((u + 2 * v) * e + v * d) = (2 * u - v) * b := by
    rw [he, hd, hc]
    ring
  have balance : u * (2 * d + b) + v * (2 * e + c) -
      ((u + 2 * v) * (2 * c) + v * (2 * c)) = 3 * u * b + v * (b - a) := by
    rw [he, hd, hc]
    ring
  have middle : 2 * (u * (2 * d + b) + v * (2 * e + c) -
      (u + 2 * v) * (2 * d)) = (2 * u - v) * b + v * (2 * a - b) := by
    rw [he, hd, hc]
    ring
  have hp := mul_pos (show 0 < 2 * u - v by omega) hb
  constructor
  · omega
  constructor
  · have h₁ : 0 < (3 * u) * b := mul_pos (by omega) hb
    have h₂ := mul_nonneg hv (show 0 ≤ b - a by omega)
    omega
  · have h := mul_nonneg hv (show 0 ≤ 2 * a - b by omega)
    omega

theorem earlierBranch_bounds (k u v : ℕ) (hu : 0 < u) (hv : v < 2 * u) :
    let target := u * targetWeight (k + 2) + v * targetWeight (k + 3)
    (u + 2 * v) * weight (k + 4) + v * weight (k + 3) < target ∧
      (u + 2 * v) * (2 * weight (k + 2)) + v * (2 * weight (k + 2)) < target ∧
      (u + 2 * v) * (2 * weight (k + 3)) < target := by
  have hc : weight (k + 2) = weight k + weight (k + 1) := Nat.fib_add_two
  have hd : weight (k + 3) = weight (k + 1) + weight (k + 2) := weight_step k
  have he : weight (k + 4) = weight (k + 2) + weight (k + 3) := weight_step (k + 1)
  have hb : 0 < weight (k + 1) := Nat.fib_pos.mpr (by omega)
  have hab : weight k ≤ weight (k + 1) := Nat.fib_le_fib_succ
  have hba := weight_next_le_twice k
  have h := earlierBranchArithmetic (weight k) (weight (k + 1)) (weight (k + 2))
    (weight (k + 3)) (weight (k + 4)) u v (by exact_mod_cast hc) (by exact_mod_cast hd)
    (by exact_mod_cast he) (by exact_mod_cast hb) (by exact_mod_cast hab) (by exact_mod_cast hba)
    (by exact_mod_cast hu) (by positivity) (by exact_mod_cast hv)
  change (u + 2 * v) * weight (k + 4) + v * weight (k + 3) <
      u * (2 * weight (k + 3) + weight (k + 1)) + v * (2 * weight (k + 4) + weight (k + 2)) ∧
    (u + 2 * v) * (2 * weight (k + 2)) + v * (2 * weight (k + 2)) <
      u * (2 * weight (k + 3) + weight (k + 1)) + v * (2 * weight (k + 4) + weight (k + 2)) ∧
    (u + 2 * v) * (2 * weight (k + 3)) <
      u * (2 * weight (k + 3) + weight (k + 1)) + v * (2 * weight (k + 4) + weight (k + 2))
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩



theorem weightPair_left (p : ℕ × ℕ) (u v : ℕ) :
    weightPair (p.1, p.1 + p.2) u v = weightPair p (u + v) v := by
  unfold weightPair
  ring

theorem weightPair_right (p : ℕ × ℕ) (u v : ℕ) :
    weightPair (p.1 + p.2, p.2) u v = weightPair p u (u + v) := by
  unfold weightPair
  ring

theorem inner_earlier_lt (k t u v : ℕ) (hu : 0 < u) (hv : v < 2 * u)
    (ht : t < weight (2 * k + 9)) :
    weightPair (pairCounts (2 * k + 10) t) (u + v) v <
      u * targetWeight (k + 2) + v * targetWeight (k + 3) := by
  have hw : weight (2 * k + 10) =
      weight (2 * k + 8) + weight (2 * k + 9) := weight_step (2 * k + 7)
  have hb : 2 ≤ weight (2 * k + 8) := Nat.fib_mono (show 3 ≤ 2 * k + 8 + 1 by omega)
  have cases := pairCounts_cases (2 * k + 6) t (by
    change t + 2 ≤ weight (2 * k + 10)
    omega)
  change (u + v) * (pairCounts (2 * k + 10) t).1 +
      v * (pairCounts (2 * k + 10) t).2 < _
  have hbound := earlierBranch_bounds k u v hu hv
  have hunit : (u + v) * 1 + v * 1 < u * targetWeight (k + 2) + v * targetWeight (k + 3) := by
    have hpos : 0 < 2 * weight (k + 3) := by
      have : 0 < weight (k + 3) := Nat.fib_pos.mpr (by omega)
      omega
    have hmul := Nat.le_mul_of_pos_right (u + 2 * v) hpos
    omega
  rcases cases with ⟨hp, he⟩ | ⟨_, he⟩ | ⟨x, _, hx, he⟩ | ⟨_, he⟩ | ⟨x, he, _, _⟩
  · change t + 2 ≤ weight (2 * k + 8) at hp
    rw [he]
    change weightPair _ (u + v) v < _
    rw [weightPair_left]
    have hs : t + 2 ≤ weight (2 * (k + 4)) := by
      rwa [show 2 * (k + 4) = 2 * k + 8 by omega]
    have h := (pair_global_bounds k).1 t hs
    rw [show 2 * (k + 4) = 2 * k + 8 by omega] at h
    unfold evenBound at h
    simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega] at h
    change weightPair (pairCounts (2 * k + 8) t) (u + v + v) v < _
    rw [show u + v + v = u + 2 * v by omega]
    rcases h with h | h | h
    · exact lt_of_le_of_lt (weightPair_le h _ _) hbound.1
    · have hle : weightPair (weight (k + 3), weight (k + 4)) (u + 2 * v) v ≤
          weightPair (weight (k + 4), weight (k + 3)) (u + 2 * v) v := by
        have hm : weight (k + 3) ≤ weight (k + 4) := Nat.fib_le_fib_succ
        have hh := Nat.mul_le_mul_left (u + v) hm
        unfold weightPair
        nlinarith
      exact lt_of_le_of_lt ((weightPair_le h _ _).trans hle) hbound.1
    · exact lt_of_le_of_lt (weightPair_le h _ _) hbound.2.1
  · rw [he]
    exact hunit
  · rw [he]
    have hs : x + 2 ≤ weight (2 * (k + 3) + 1) := by
      rwa [show 2 * (k + 3) + 1 = 2 * k + 6 + 1 by omega]
    have hbnd := oddBound_sum k ((pair_global_bounds k).2.1 x hs)
    rw [show 2 * (k + 3) + 1 = 2 * k + 6 + 1 by omega] at hbnd
    have hmul := Nat.mul_le_mul_left (u + 2 * v) hbnd
    exact lt_of_le_of_lt (by nlinarith) hbound.2.2
  · rw [he]
    exact hunit
  · change t = weight (2 * k + 9) + x at he
    omega

def candidateOffset : ℕ → ℕ
  | 0 => 3
  | 1 => 29
  | d + 2 => weight (2 * d + 9) + candidateOffset d

theorem exact_offset (d u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hv : v < 2 * u)
    (hstrict : d = 1 → u < v) :
    let offset := candidateOffset d
    let target := u * targetWeight d + v * targetWeight (d + 1)
    offset + 2 ≤ weight (2 * d + 8) ∧
      weightPair (pairCounts (2 * d + 8) offset) u v = target ∧
      ∀ t < offset, weightPair (pairCounts (2 * d + 8) t) u v ≠ target := by
  induction d using Nat.twoStepInduction generalizing u v with
  | zero => exact ⟨by decide, earliest_odd_terminal u v hu (by omega)⟩
  | one => exact ⟨by decide, earliest_even_terminal u v hu (hstrict rfl) hv⟩
  | more k ih _ =>
    have ⟨hwidth, heq, hmin⟩ := ih (u + v) (u + 2 * v) (by omega) (by omega)
      (by omega) (by intro _; omega)
    simp only [candidateOffset, show 2 * (k + 2) + 8 = 2 * k + 12 by omega]
    change weight (2 * k + 9) + candidateOffset k + 2 ≤ weight (2 * k + 12) ∧ _
    have hwidth' : weight (2 * k + 9) + candidateOffset k + 2 ≤ weight (2 * k + 10) := by
      have hstep : weight (2 * k + 10) =
          weight (2 * k + 8) + weight (2 * k + 9) := weight_step (2 * k + 7)
      omega
    have hmono : weight (2 * k + 10) ≤ weight (2 * k + 12) :=
      Nat.fib_mono (by omega)
    have hreduce (t : ℕ) (ht : t + 2 ≤ weight (2 * k + 10)) :
        weightPair (pairCounts (2 * k + 12) t) u v =
          weightPair (pairCounts (2 * k + 10) t) (u + v) v := by
      rw [show 2 * k + 12 = 2 * k + 8 + 4 by omega, pairCounts_left _ t ht, weightPair_left]
    have hright (t : ℕ) (ht : t + 2 ≤ weight (2 * k + 8)) :
        weightPair (pairCounts (2 * k + 10) (weight (2 * k + 9) + t)) (u + v) v =
          weightPair (pairCounts (2 * k + 8) t) (u + v) (u + 2 * v) := by
      rw [show 2 * k + 10 = 2 * k + 6 + 4 by omega, pairCounts_right _ t ht, weightPair_right]
      rw [show u + v + v = u + 2 * v by omega]
    refine ⟨hwidth'.trans hmono, ?_, ?_⟩
    · rw [hreduce _ hwidth', hright _ hwidth, heq, targetWeight_invariant]
    · intro t ht
      rw [hreduce t (by omega)]
      by_cases h : t < weight (2 * k + 9)
      · exact ne_of_lt (inner_earlier_lt k t u v hu hv h)
      · let q := t - weight (2 * k + 9)
        have hq : q < candidateOffset k := by omega
        have hqeq : t = weight (2 * k + 9) + q := by omega
        rw [hqeq, hright q (by omega), targetWeight_invariant]
        exact hmin q hq



theorem small_pair_sums :
    ∀ m : Fin 7, ∀ t : Fin (weight m - 1),
     (boundedPair m t).1 + (boundedPair m t).2 ≤ 5 := by
  decide +kernel

theorem pair_sum_before (i m t : ℕ) (hi : 1 ≤ i)
    (hm : m ≤ 2 * i + 9) (ht : t + 2 ≤ weight m) :
    (pairCounts m t).1 + (pairCounts m t).2 ≤ 2 * weight (i + 4) := by
  by_cases hsmall : m < 7
  · have hmpos : 0 < m := by
      by_contra! he
      have hzero : m = 0 := by omega
      rw [hzero] at ht
      have : weight 0 = 1 := by decide
      omega
    rw [pairCounts_bounded m t ht hmpos]
    have h : (boundedPair m t).1 + (boundedPair m t).2 ≤ 5 :=
      small_pair_sums ⟨m, hsmall⟩ ⟨t, by change t < weight m - 1; omega⟩
    have hm : 3 ≤ weight (i + 4) := Nat.fib_mono (by omega : 4 ≤ i + 4 + 1)
    omega
  · let s := m / 2
    have hs : s ≤ i + 4 := by omega
    have hmono : weight s ≤ weight (i + 4) := Nat.fib_mono (by omega)
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · have hn : m = 2 * s := by omega
      have hs' : 4 ≤ s := by omega
      let k := s - 4
      have hk : k + 4 = s := by omega
      have ht' : t + 2 ≤ weight (2 * (k + 4)) := by rwa [hk, ← hn]
      have h := evenBound_sum k ((pair_global_bounds k).1 t ht')
      rw [hk, ← hn] at h
      have hindex : k + 5 = s + 1 := by omega
      rw [hindex] at h
      have hd := weight_next_le_twice s
      omega
    · have hn : m = 2 * s + 1 := by omega
      have hs' : 3 ≤ s := by omega
      let k := s - 3
      have hk : k + 3 = s := by omega
      have ht' : t + 2 ≤ weight (2 * (k + 3) + 1) := by rwa [hk, ← hn]
      have h := oddBound_sum k ((pair_global_bounds k).2.1 t ht')
      rw [hk, ← hn] at h
      omega

theorem find_weight_interval (k n : ℕ) (hn : 2 ≤ n) (h : n < weight (k + 2)) :
    ∃ m < k, weight (m + 2) ≤ n ∧ n < weight (m + 3) := by
  induction k with
  | zero =>
    have : weight 2 = 2 := by decide
    change n < weight 2 at h
    omega
  | succ k ih =>
    by_cases hl : n < weight (k + 2)
    · obtain ⟨m, hm, hlo, hhi⟩ := ih hl
      exact ⟨m, by omega, hlo, hhi⟩
    · exact ⟨k, by omega, by omega, h⟩

theorem partitionCount_before_lead (i n : ℕ) (hi : 1 ≤ i)
    (hn : n < weight (2 * i + 11)) :
    partitionCount n ≤ 2 * weight (i + 4) := by
  by_cases hzero : n ≤ 1
  · have hpos : 0 < weight (i + 4) := Nat.fib_pos.mpr (by omega)
    interval_cases n
    · rw [partitionCount_zero]
      omega
    · rw [partitionCount_one]
      omega
  have hn' : n < weight ((2 * i + 9) + 2) := hn
  obtain ⟨m, hm, hl, hh⟩ := find_weight_interval (2 * i + 9) n (by omega) hn'
  let t := n - weight (m + 2)
  have hn_eq : n = weight (m + 2) + t := by omega
  have hstep := weight_step m
  have ht : t < weight (m + 1) := by omega
  rw [hn_eq, partitionCount_recurrence m t ht]
  split
  · exact pair_sum_before i (m + 1) t hi (by omega) ‹_›
  · have he : t = weight (m + 1) - 1 := by omega
    rw [he, partitionCount_before_weight, add_zero]
    have hpos : 0 < weight (i + 4) := Nat.fib_pos.mpr (by omega)
    omega

theorem targetWeight_triple (i : ℕ) :
    targetWeight (i + 1) + targetWeight (i + 2) =
      weight i + weight (i + 3) + weight (i + 5) := by
  change 2 * weight (i + 2) + weight i + (2 * weight (i + 3) + weight (i + 1)) =
    weight i + weight (i + 3) + weight (i + 5)
  have h1 : weight (i + 4) = weight (i + 2) + weight (i + 3) := weight_step (i + 1)
  have h2 : weight (i + 5) = weight (i + 3) + weight (i + 4) := weight_step (i + 2)
  have h3 : weight (i + 3) = weight (i + 1) + weight (i + 2) := weight_step i
  omega

theorem triple_gt_previous_bound (i : ℕ) :
    2 * weight (i + 4) < weight i + weight (i + 3) + weight (i + 5) := by
  have h1 : weight (i + 2) = weight i + weight (i + 1) := Nat.fib_add_two
  have h2 : weight (i + 4) = weight (i + 2) + weight (i + 3) := weight_step (i + 1)
  have h3 : weight (i + 5) = weight (i + 3) + weight (i + 4) := weight_step (i + 2)
  have h4 : weight (i + 3) = weight (i + 1) + weight (i + 2) := weight_step i
  have hp : 0 < weight (i + 2) := Nat.fib_pos.mpr (by omega)
  omega

def minimumCandidate (i : ℕ) : ℕ := weight (2 * i + 11) + candidateOffset (i + 1)

theorem minimumCandidate_exact (i : ℕ) (hi : 1 ≤ i) :
    let target := weight i + weight (i + 3) + weight (i + 5)
    partitionCount (minimumCandidate i) = target ∧
      ∀ n < minimumCandidate i, partitionCount n ≠ target := by
  have ⟨hwidth, heq, hmin⟩ := exact_offset (i + 1) 1 1 (by decide) (by decide)
    (by decide) (by omega)
  have hidx : 2 * (i + 1) + 8 = 2 * i + 10 := by omega
  rw [hidx] at hwidth heq hmin
  have heq' : weightPair (pairCounts (2 * i + 10) (candidateOffset (i + 1))) 1 1 =
      weight i + weight (i + 3) + weight (i + 5) := by
    have h := targetWeight_triple i
    simpa only [one_mul, show i + 1 + 1 = i + 2 by omega, h] using heq
  have hC (t : ℕ) (ht : t + 2 ≤ weight (2 * i + 10)) :
      partitionCount (weight (2 * i + 11) + t) =
        weightPair (pairCounts (2 * i + 10) t) 1 1 := by
    have ht' : t < weight (2 * i + 9 + 1) := by
      rw [show 2 * i + 9 + 1 = 2 * i + 10 by omega]
      omega
    rw [show 2 * i + 11 = 2 * i + 9 + 2 by omega, partitionCount_recurrence _ _ ht']
    rw [show 2 * i + 9 + 1 = 2 * i + 10 by omega, ite_eq_left ht]
    simp [weightPair, pairCounts]
  refine ⟨(hC _ hwidth).trans heq', ?_⟩
  intro n hn
  by_cases hsmall : n < weight (2 * i + 11)
  · exact ne_of_lt ((partitionCount_before_lead i n hi hsmall).trans_lt (triple_gt_previous_bound i))
  · let t := n - weight (2 * i + 11)
    have hn_eq : n = weight (2 * i + 11) + t := by omega
    have ht : t < candidateOffset (i + 1) := by
      unfold minimumCandidate at hn
      omega
    rw [hn_eq, hC t (by omega)]
    have he := targetWeight_triple i
    simpa only [one_mul, show i + 1 + 1 = i + 2 by omega, he] using hmin t ht

def offsetIndices : ℕ → Finset ℕ
  | 0 => {3}
  | 1 => {5, 7}
  | d + 2 => insert (2 * d + 9) (offsetIndices d)

theorem offsetIndices_bound (d : ℕ) :
    ∀ j ∈ offsetIndices d, 1 ≤ j ∧ j % 2 = 1 ∧ j ≤ 2 * d + 5 := by
  induction d using Nat.twoStepInduction with
  | zero => simp [offsetIndices]
  | one =>
    intro j hj
    simp [offsetIndices] at hj
    rcases hj with rfl | rfl <;> decide
  | more d ih _ =>
    intro j hj
    simp only [offsetIndices, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · omega
    · obtain ⟨h1, h2, h3⟩ := ih j hj
      exact ⟨h1, h2, by omega⟩

theorem offsetIndices_sum (d : ℕ) :
    (∑ j ∈ offsetIndices d, weight j) = candidateOffset d := by
  induction d using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more d ih _ =>
    have hn : 2 * d + 9 ∉ offsetIndices d := fun h => by
      have hh := (offsetIndices_bound d _ h).2.2
      omega
    rw [offsetIndices, candidateOffset, Finset.sum_insert hn, ih]

theorem candidate_simple_partition (i : ℕ) :
    ∃ s : Finset ℕ, isPartition (minimumCandidate i) s ∧
      (∀ a ∈ s, ∀ b ∈ s, a < b → a + 2 ≤ b) ∧
      (∀ a ∈ s, ∀ b ∈ s, a % 2 = b % 2) := by
  let s := insert (2 * i + 11) (offsetIndices (i + 1))
  have hpos (j : ℕ) (hj : j ∈ s) : 1 ≤ j ∧ j % 2 = 1 := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · omega
    · exact ⟨(offsetIndices_bound _ _ hj).1, (offsetIndices_bound _ _ hj).2.1⟩
  have hn : 2 * i + 11 ∉ offsetIndices (i + 1) := fun h => by
    have hb := (offsetIndices_bound _ _ h).2.2
    omega
  refine ⟨s, ⟨fun j hj => (hpos j hj).1, ?_⟩, ?_, ?_⟩
  · unfold s minimumCandidate
    rw [Finset.sum_insert hn, offsetIndices_sum]
  · intro a ha b hb hlt
    have h1 := (hpos a ha).2
    have h2 := (hpos b hb).2
    omega
  · intro a ha b hb
    rw [(hpos a ha).2, (hpos b hb).2]



theorem wishpool_solution : wishpool_target_prop := by
  intro i hi
  have htarget : 1 < weight i + weight (i + 3) + weight (i + 5) := by
    have hp : 0 < weight (i + 4) := Nat.fib_pos.mpr (by omega)
    have hbound := triple_gt_previous_bound i
    omega
  have hcandidate : 0 < minimumCandidate i := by
    have hp : 0 < weight (2 * i + 11) := Nat.fib_pos.mpr (by omega)
    unfold minimumCandidate
    omega
  obtain ⟨heq, hmin⟩ := minimumCandidate_exact i hi
  refine ⟨htarget, minimumCandidate i, hcandidate, heq, ?_, candidate_simple_partition i⟩
  intro m _ hm
  by_contra! h
  exact hmin m h hm
