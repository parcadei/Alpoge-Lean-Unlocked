import Mathlib
import P.LatticeMulShiftBound_M82281
import P.AdicTensorFiltration_M70519
import P.WittMatrixEstimate_M50276
import P.MaximalIdealAboveBound_M83966
import P.AddHomExactSequenceBound_M74996
import P.NonemptyKernelQuotientEquiv_M20016

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace Local_1

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open Deduction_1.two_operator_vanishing_principle.FiniteGroupCounting_1

private theorem exists_integral_normal_basis_generator (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have h_loc_1026 : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) h_loc_1026)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) h_loc_1026) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem additive_end_pow_apply {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (to_additive_end φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (to_additive_end φ ^ i) (to_additive_end φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem additive_geometric_sum_apply {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    endomorphism_power (to_additive_end φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← additive_end_pow_apply]
    simp only [endomorphism_power, Finset.sum_range_succ]
    rfl

private theorem additive_end_pow_eq_one {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : to_additive_end φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (additive_end_pow_apply φ n x).trans (by rw [h]; rfl)

private noncomputable def exists_bounded_stabilizer_lift {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem coe_iterate_stabilizer_lift {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((exists_bounded_stabilizer_lift φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem cyclic_norm_coboundary {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    endomorphism_level_condition (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n ∧ endomorphism_coefficient (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n = 1 := by
  have hs0 : Subsingleton (integral_differential_tensor_lattice (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n) := by
    suffices hz : ∀ a : integral_differential_tensor_lattice (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (endomorphism_power (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n)
      have hx : (1 - to_additive_end (exists_bounded_stabilizer_lift φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : exists_bounded_stabilizer_lift φ W h u = u := by
        have h2 : u / exists_bounded_stabilizer_lift φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have h_loc_19603 : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 h_loc_19603
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (additive_geometric_sum_apply _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [coe_iterate_stabilizer_lift]
      exact hwu
  have hs1 : Subsingleton (iterate_fixed_points (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n) := by
    suffices hz : ∀ a : iterate_fixed_points (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - to_additive_end (exists_bounded_stabilizer_lift φ W h))
      have hx : endomorphism_power (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show endomorphism_power (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n (x : Additive W) = _ from additive_geometric_sum_apply _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (exists_bounded_stabilizer_lift φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [coe_iterate_stabilizer_lift] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / exists_bounded_stabilizer_lift φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [endomorphism_coefficient, Nat.card_of_subsingleton (0 : integral_differential_tensor_lattice (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n),
    Nat.card_of_subsingleton (0 : iterate_fixed_points (to_additive_end (exists_bounded_stabilizer_lift φ W h)) n)]
  norm_num

private theorem quotient_cyclic_norm_condition {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    endomorphism_level_condition (to_additive_end (exists_bounded_stabilizer_lift φ W hW)) n →
      endomorphism_level_condition (to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        endomorphism_level_condition (to_additive_end φ) n ∧ endomorphism_coefficient (to_additive_end φ) n =
          endomorphism_coefficient (to_additive_end (exists_bounded_stabilizer_lift φ W hW)) n *
            endomorphism_coefficient (to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : to_additive_end (exists_bounded_stabilizer_lift φ W hW) ^ n = 1 :=
    additive_end_pow_eq_one _ n fun x => Subtype.ext ((coe_iterate_stabilizer_lift φ W hW n x).trans (hφ x))
  have hB : to_additive_end φ ^ n = 1 := additive_end_pow_eq_one φ n hφ
  have exists_strip_exp_power : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine additive_end_pow_eq_one _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [exists_strip_exp_power, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := add_hom_exact_sequence_bound (to_additive_end (exists_bounded_stabilizer_lift φ W hW)) (to_additive_end φ)
    (to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem subgroup_factorization_descent {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (endomorphism_level_condition (to_additive_end (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      endomorphism_level_condition (to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    endomorphism_coefficient (to_additive_end (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      endomorphism_coefficient (to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (to_additive_end (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := iterate_fixed_points_add_equiv _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold endomorphism_coefficient
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem cyclic_action_prod_eq (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (arithmeticAction_1 K M F σ)^[i] x = isi_100 K M F x := by
  classical
  unfold isi_100
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (tensor_action_pow σ i x).symm

private theorem coe_iterate_tensor_units_aut (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((tensor_units_aut K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (arithmeticAction_1 K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem tensor_norm_end_formula (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    endomorphism_level_condition (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      endomorphism_coefficient (to_additive_end (tensor_units_aut K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / ideal_index_1 K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := exists_integral_normal_basis_generator K M
  obtain ⟨c, h1, hmul⟩ := exists_lattice_mul_shift (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have h_iff_27 := lattice_embedding_product_bound (v := v) α hα c hmul _ hj
  have h_loc_11551 : ∀ u ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1),
      tensor_units_aut K M (v.adicCompletion K) σ u ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [h_iff_27] at hu ⊢
    have he : ((tensor_units_aut K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        arithmeticAction_1 K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact arithmetic_action_mem_lattice α σ _ _ hu
  have h_loc_12324 : ∀ u, (tensor_units_aut K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [coe_iterate_tensor_units_aut, ← tensor_action_pow, pow_orderOf_eq_one, one_matrix_action]
  have h_le_7797 := lattice_mul_shift_bound (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1), tensor_units_aut K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (tensor_units_aut K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : arithmeticAction_1 K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, h_loc_16518⟩ := h_le_7797.1 u ((h_iff_27 u).mp hu) hact
    refine ⟨w, (h_iff_27 w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [coe_iterate_tensor_units_aut]
    rw [cyclic_action_prod_eq K M _ σ hσ]
    exact h_loc_16518
  have h_loc_21736 : ∀ u ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (tensor_units_aut K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1), u * tensor_units_aut K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : isi_100 K M (v.adicCompletion K) u = 1 := by
      rw [← cyclic_action_prod_eq K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [coe_iterate_tensor_units_aut] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := h_le_7797.2 u ((h_iff_27 u).mp hu) hn1
    exact ⟨w, (h_iff_27 w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := adic_tensor_filtration (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, h_ne_zero_699, h_le_2487⟩ := hb
  have hι : ∀ y : Mˣ, tensor_units_aut K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show arithmeticAction_1 K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      arithmetic_action_on_smul]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ adic_unit_subgroup K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := lattice_filtration_mul_bound_1 (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨h_finite_114, h_arg_13116⟩ := cyclic_norm_coboundary _ _ h_loc_11551 (orderOf σ) h0 h_loc_21736
  obtain ⟨h_loc_3705, h_le_3344⟩ := maximal_ideal_above_bound σ hσ v.asIdeal v.isMaximal _ (hψ σ) h_ne_zero_699 h_le_2487
  obtain ⟨pol_110, polynomial_relation_iff⟩ := subgroup_factorization_descent _ _ h_loc_11551 _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := quotient_cyclic_norm_condition _ _ h_loc_11551 (orderOf σ) h_loc_12324 h_finite_114 (pol_110 h_loc_3705)
  exact ⟨hfin, by rw [heq, h_arg_13116, ← polynomial_relation_iff, h_le_3344, one_mul]⟩

end Local_1

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
