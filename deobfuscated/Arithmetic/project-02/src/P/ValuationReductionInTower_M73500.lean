import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.NaturalValuation

open w_arith.PolynomialLinearAlgebra_1.Genus_1

def laurent_series_map_add_hom {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem laurent_map_apply {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) :
    laurent_series_map_add_hom ρ y = y.map ρ := rfl

theorem map_laurent_single_zero {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) :
    laurent_series_map_add_hom ρ (HahnSeries.single 0 c) = HahnSeries.single 0 (ρ c) := by
  ext n
  simp [laurent_map_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem le_order_top_of_coeff_eq_zero {R : Type} [CommRing R] {y : R⸨X⸩} {m : ℤ} (h : ∀ n < m, y.coeff n = 0) :
    (m : WithTop ℤ) ≤ y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy, WithTop.coe_le_coe]
  by_contra hlt
  exact (mt HahnSeries.coeff_order_eq_zero.mp hy) (h _ (lt_of_not_ge hlt))

theorem laurent_series_condition_mul {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) :
    laurent_series_condition (a + b) (y * z) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; exact zero_ne_one hy.1
  have h_loc_8439 : z ≠ 0 := fun h => by simp [h] at hz; exact zero_ne_one hz.1
  have hyo : y.order = -(a : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp hy0) (hy.2 _ (lt_of_not_ge h)))
  have h_ne_208 : z.order = -(b : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hz.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp h_loc_8439) (hz.2 _ (lt_of_not_ge h)))
  constructor
  · have := HahnSeries.coeff_mul_order_add_order y z
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hyo, h_ne_208, hy.1, hz.1, one_mul] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    calc (n : WithTop ℤ) < ((-(a : ℤ) + -(b : ℤ) : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_lt_coe]; push_cast at hn; omega
      _ = ((-(a : ℤ) : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) := by push_cast; rfl
      _ ≤ y.orderTop + z.orderTop := add_le_add (le_order_top_of_coeff_eq_zero hy.2) (le_order_top_of_coeff_eq_zero hz.2)
      _ ≤ (y * z).orderTop := HahnSeries.orderTop_add_le_mul

theorem frobenius_substitution_bound {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (hρ : Function.Injective ρ)
    {y : S⸨X⸩} (hy : BoundedFiltration ρ.range y) : ∃ y₀ : R⸨X⸩, y₀.map ρ = y := by
  choose c hc using hy
  have hsupp : Function.support c ⊆ y.support := by
    intro n hn h
    apply hn
    apply hρ
    rw [hc n, map_zero]
    exact h
  refine ⟨⟨c, y.isPWO_support.mono hsupp⟩, ?_⟩
  ext n
  exact hc n

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]

def valuation_reduction_in_tower (A : Subalgebra K K⸨X⸩) : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  carrier := {z | ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z}
  mul_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y * y', ?_, ?_⟩
    · rw [← laurent_map_apply, map_mul]
      exact A.mul_mem hy hy'
    · rw [← laurent_map_apply, map_mul]
      rfl
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y + y', ?_, ?_⟩
    · rw [← laurent_map_apply, map_add]
      exact A.add_mem hy hy'
    · rw [← laurent_map_apply, map_add]
      rfl
  algebraMap_mem' := by
    intro c
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨HahnSeries.single 0 c, ?_, ?_⟩
    · rw [← laurent_map_apply, map_laurent_single_zero, ← algebra_map_eq_single_zero_3]
      exact A.algebraMap_mem _
    · rw [← laurent_map_apply, map_laurent_single_zero, algebra_map_eq_single_zero_3]

theorem mem_valuation_reduction_iff {A : Subalgebra K K⸨X⸩} {z : (ResidueField O)⸨X⸩} :
    z ∈ valuation_reduction_in_tower (O := O) A ↔ ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z := Iff.rfl

variable [IsFractionRing O K]

theorem residue_specialization_of_core {g : ℕ} (C : FixedPairDecomposition K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, laurent_series_condition j y ∧ BoundedFiltration (algebraMap O K).range y)
    (m : ℕ) (hm : 2 * g ≤ m) : ∃ u : O⸨X⸩, u.map (algebraMap O K) ∈ C.ring ∧ laurent_series_condition m u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases h_le_1907 : m ≤ 4 * g
  · obtain ⟨y, hyA, h_loc_22616, h_mem_1530⟩ := hy m ⟨hm, h_le_1907⟩
    obtain ⟨u, rfl⟩ := frobenius_substitution_bound (algebraMap O K) (IsFractionRing.injective O K) h_mem_1530
    refine ⟨u, hyA, ?_, ?_⟩
    · apply IsFractionRing.injective O K
      simpa using h_loc_22616.1
    · intro n hn
      apply IsFractionRing.injective O K
      simpa using h_loc_22616.2 n hn
  · obtain ⟨u, hu, hum⟩ := ih (m - 2 * g) (by omega) (by omega)
    obtain ⟨v, wed_100, hvm⟩ := ih (2 * g) (by omega) le_rfl
    refine ⟨u * v, ?_, ?_⟩
    · rw [← laurent_map_apply, map_mul]
      exact C.ring.mul_mem hu wed_100
    · have := laurent_series_condition_mul hum hvm
      rwa [Nat.sub_add_cancel (by omega)] at this

theorem laurent_reduction_of_bounded_filtration {g : ℕ} (C : FixedPairDecomposition K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, laurent_series_condition j y ∧ BoundedFiltration (algebraMap O K).range y)
    {z : (ResidueField O)⸨X⸩} (hz : z ∈ valuation_reduction_in_tower (O := O) C.ring) (N : ℕ) (hN : 2 * g ≤ N + 1)
    (h_le_7404 : ∀ n < -(N : ℤ), z.coeff n = 0) :
    ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = z ∧ ∀ n < -(N : ℤ), y.coeff n = 0 := by
  obtain ⟨y₀, h_arg_10332, rfl⟩ := hz
  suffices H : ∀ (d : ℕ) (y : O⸨X⸩), y.map (algebraMap O K) ∈ C.ring →
      y.map (residue O) = y₀.map (residue O) → (∀ n < -((N + d : ℕ) : ℤ), y.coeff n = 0) →
      ∃ y' : O⸨X⸩, y'.map (algebraMap O K) ∈ C.ring ∧ y'.map (residue O) = y₀.map (residue O) ∧
        ∀ n < -(N : ℤ), y'.coeff n = 0 by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ n < -((N + d : ℕ) : ℤ), y₀.coeff n = 0 := by
      refine ⟨(-y₀.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
      push_cast at hn
      omega
    exact H d y₀ h_arg_10332 rfl hd
  intro d
  induction d with
  | zero =>
    intro y hyA hyr h_loc_14963
    exact ⟨y, hyA, hyr, by simpa using h_loc_14963⟩
  | succ d ih =>
    intro y hyA hyr h_loc_14963
    obtain ⟨u, h_le_5357, hum⟩ := residue_specialization_of_core C hg hy (N + (d + 1)) (by omega)
    have hc : residue O (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) = 0 := by
      have := congrArg (fun w => w.coeff (-((N + (d + 1) : ℕ) : ℤ))) hyr
      simp only [HahnSeries.map_coeff] at this
      rw [this]
      exact h_le_7404 _ (by push_cast; omega)
    refine ih (y - HahnSeries.single 0 (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) * u) ?_ ?_ ?_
    · rw [← laurent_map_apply, map_sub, map_mul, map_laurent_single_zero, ← algebra_map_eq_single_zero_3]
      exact C.ring.sub_mem hyA (C.ring.mul_mem (C.ring.algebraMap_mem _) h_le_5357)
    · rw [← laurent_map_apply, map_sub, map_mul, map_laurent_single_zero, hc, HahnSeries.single_eq_zero,
        zero_mul, sub_zero]
      exact hyr
    · intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_zero_mul]
      rcases lt_or_eq_of_le (show n ≤ -((N + (d + 1) : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
      · rw [h_loc_14963 n h, hum.2 n h, mul_zero, sub_zero]
      · rw [h, hum.1, mul_one, sub_self]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.NaturalValuation
