import Mathlib
import P.ExistsBoundedStabilizerLift_M55061
import P.ExistsScalarOfGaloisFixed_M79655
import P.TensorUnitsHilbertNinety_M82355

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1

private lemma tensor_units_aut_one {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : tensor_units_aut K M F 1 u = u :=
  Units.ext (by change arithmeticAction_1 K M F 1 (u : F ⊗[K] M) = u; exact one_matrix_action _)

private lemma additive_tensor_aut_pow {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((to_additive_end (tensor_units_aut K M F σ)) ^ i) x = Additive.ofMul (tensor_units_aut K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, tensor_units_aut_one]; rfl
  | succ i ih =>
    rw [pow_succ' (to_additive_end (tensor_units_aut K M F σ)) i, pow_succ' σ i, tensor_units_aut_mul]
    change (to_additive_end (tensor_units_aut K M F σ)) (((to_additive_end (tensor_units_aut K M F σ)) ^ i) x) = _
    rw [ih]
    rfl

private lemma sum_add_end_apply_1 {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

private lemma tensor_units_endomorphism_power {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    endomorphism_power (to_additive_end (tensor_units_aut K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, tensor_units_aut K M F (σ ^ i) u) := by
  rw [endomorphism_power, sum_add_end_apply_1]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [additive_tensor_aut_pow]
  rfl

private lemma cyclic_product_eq_norm {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), arithmeticAction_1 K M F (σ ^ i) x = isi_100 K M F x := by
  classical
  rw [isi_100, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

private lemma tensor_norm_one {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : isi_100 K M F 1 = 1 := by
  simp only [isi_100, map_one, Finset.prod_const_one]

private lemma tensor_norm_mul {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    isi_100 K M F (x * y) = isi_100 K M F x * isi_100 K M F y := by
  simp [isi_100, map_mul, Finset.prod_mul_distrib]

private lemma mem_local_norm_group_iff {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ local_norm_subgroup K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        isi_100 K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, tensor_norm_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, tensor_norm_mul, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : isi_100 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← tensor_norm_mul, Units.inv_mul, tensor_norm_one]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = isi_100 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = isi_100 K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem local_norm_group_index (hcyc : IsCyclic Gal(M/K)) :
    (local_norm_subgroup K M v).index = Module.finrank K M / ideal_index_1 K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have exists_bounded_lattice_generators_1 : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := tensor_norm_end_formula (v := v) σ hσ
  have hm1 : Nat.card (iterate_fixed_points (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (endomorphism_power (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change endomorphism_power (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [tensor_units_endomorphism_power] at hx'
    have height_bound_prod : ∏ i ∈ Finset.range (orderOf σ), arithmeticAction_1 K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := tensor_units_hilbert_ninety σ hσ x.toMul height_bound_prod
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (tensor_units_aut K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / tensor_units_aut K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (arithmetic_action_map_1 σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : tensor_units_aut K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : arithmeticAction_1 K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have szp_100 : ∀ τ : Gal(M/K),
        arithmeticAction_1 K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [tensor_action_pow]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := exists_scalar_of_galois_fixed _ szp_100
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((endomorphism_power (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)).ker).comap π =
        (local_norm_subgroup K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ local_norm_subgroup K M v
    rw [mem_local_norm_group_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : endomorphism_power (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [tensor_units_endomorphism_power] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← cyclic_product_eq_norm σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (tensor_units_endomorphism_power σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← cyclic_product_eq_norm σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), tensor_units_aut K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (integral_differential_tensor_lattice (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (local_norm_subgroup K M v).index := by
    change ((endomorphism_power (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [endomorphism_coefficient, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (integral_differential_tensor_lattice (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / ideal_index_1 K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, exists_bounded_lattice_generators_1]

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
