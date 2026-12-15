module
public import P.SpecializationAtMarkedPoint_M99642
public import P.FinitePlaceSumLe_M83490

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open NumberField MvPolynomial Module AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

namespace absolute_value_valuation_compatibility_1

theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem aeval_congr {R L σ : Type} [CommSemiring R] [CommSemiring L] [Algebra R L] {f f' : σ → L}
    (h : ∀ i, f i = f' i) (q : MvPolynomial σ R) : aeval f q = aeval f' q := by
  rw [funext h]

theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem _)]
  exact map_zero z.φ

theorem val_100 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem _)]
  exact map_one z.φ

theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_mul]
  rfl

theorem has_value_at_add {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z (add_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_add]
  rfl

theorem place_val_linear_combination {K F ι : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, place_val_zero z]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ z.A := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, has_value_at_add z (hx i (Finset.mem_insert_self i s)) (sum_mem hs),
      ih hs]

theorem place_aeval {K F σ : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (μ : MvPolynomial σ ℤ) : aeval x μ ∈ z.A ∧ z.val (aeval x μ) = aeval (fun i => z.val (x i)) μ := by
  let xa : σ → z.A := fun i => ⟨x i, hx i⟩
  have h : aeval x μ = (aeval xa μ : z.A) :=
    (MvPolynomial.comp_aeval_apply (f := xa) (z.A.subtype : z.A →+* K).toIntAlgHom μ).symm
  have hm : aeval x μ ∈ z.A := h ▸ (aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem z hm]
  have h2 : (⟨aeval x μ, hm⟩ : z.A) = aeval xa μ := Subtype.ext h
  rw [h2]
  refine (MvPolynomial.comp_aeval_apply (f := xa) z.φ.toIntAlgHom μ).trans ?_
  exact aeval_congr (fun i => (val_eq_hom_of_mem z (hx i)).symm) μ

theorem place_aeval_int {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A)
    (μ : Polynomial ℤ) : Polynomial.aeval x μ ∈ z.A ∧ z.val (Polynomial.aeval x μ) = Polynomial.aeval (z.val x) μ := by
  let xa : z.A := ⟨x, hx⟩
  have h : Polynomial.aeval x μ = (Polynomial.aeval xa μ : z.A) :=
    Polynomial.aeval_algHom_apply (z.A.subtype : z.A →+* K).toIntAlgHom xa μ
  have hm : Polynomial.aeval x μ ∈ z.A := h ▸ (Polynomial.aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem z hm, val_eq_hom_of_mem z hx]
  have h2 : (⟨Polynomial.aeval x μ, hm⟩ : z.A) = Polynomial.aeval xa μ := Subtype.ext h
  rw [h2]
  exact (Polynomial.aeval_algHom_apply z.φ.toIntAlgHom xa μ).symm

theorem coe_aeval_intermediate_field {C σ : Type} [Field C] [CharZero C] (K : IntermediateField ℚ C) (v : σ → K) (μ : MvPolynomial σ ℤ) :
    ((aeval v μ : K) : C) = aeval (fun i => (v i : C)) μ :=
  MvPolynomial.comp_aeval_apply (f := v) (K.val : K →+* C).toIntAlgHom μ

theorem aeval_specialise {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (x : Fin (r + 1) → L) :
    aeval x (GeneratedCotangent_1.specialise_1 θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  refine (MvPolynomial.comp_aeval_apply
    (f := fun o : Option (Fin (r + 1)) => o.elim (C θ) (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))
    (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L).toRingHom.toIntAlgHom q).trans ?_
  refine aeval_congr (fun o => ?_) q
  cases o with
  | none => exact aeval_C x θ
  | some l => exact aeval_X x l

theorem pair_product_le_full_product {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) {q₀ q₁ : κ}
    (hq : q₀ ≠ q₁) : max 1 (f (t q₀)) ^ g * max 1 (f (t q₁)) ^ g ≤ tuple_max_one_pow_prod f g t := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun q => max 1 (f (t q)) ^ g)
    (Finset.subset_univ {q₀, q₁}) (fun i _ => by positivity) (fun i _ _ => one_le_pow₀ (le_max_left _ _))
  rwa [Finset.prod_pair hq] at h

theorem polynomial_family_bound_nonneg {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : 0 ≤ tuple_max_one_pow_prod f g t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem abs_monomial_le_sup_pow {F σ : Type} [Field F] (f : AbsoluteValue F ℝ) {g : ℕ} (m : σ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ g) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, f (x i) ≤ T) :
    f (∏ i ∈ m.support, x i ^ m i) ≤ T ^ g := by
  rw [map_prod]
  calc ∏ i ∈ m.support, f (x i ^ m i) ≤ ∏ i ∈ m.support, T ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => apply_nonneg f _) fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg f _) (hx i) _
    _ = T ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ g := pow_le_pow_right₀ hT hm

theorem abs_aeval_le_of_bounded {F σ : Type} [Field F] [NumberField F] (v : InfinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : Bounded_1 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, v (x i) ≤ T) :
    v (aeval x q) ≤ 2 ^ g * T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc v (∑ m ∈ q.support, algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i)
        ≤ ∑ m ∈ q.support, v (algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i) :=
          AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ) * T ^ g := Finset.sum_le_sum fun m hm => by
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (abs_monomial_le_sup_pow v.1 m ((le_totalDegree hm).trans hq.1) x hT hx)
          (apply_nonneg v _) (by positivity)
        rw [eq_intCast, InfinitePlace.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = (∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ)) * T ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 ^ g * T ^ g := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.2) (by positivity)

theorem abs_aeval_le_of_bounded_1 {F σ : Type} [Field F] [NumberField F] (w : FinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : Bounded_1 g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, w (x i) ≤ T) :
    w (aeval x q) ≤ T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ (by positivity) fun m hm => ?_
  rw [map_mul]
  calc w (algebraMap ℤ F (q.coeff m)) * w (∏ i ∈ m.support, x i ^ m i) ≤ 1 * T ^ g :=
        mul_le_mul (valuation_approximation_property_1.finite_place_le_one_of_is_integral w isIntegral_algebraMap)
          (abs_monomial_le_sup_pow w.1 m ((le_totalDegree hm).trans hq.1) x hT hx) (apply_nonneg w _) zero_le_one
    _ = T ^ g := one_mul _

end absolute_value_valuation_compatibility_1

open absolute_value_valuation_compatibility_1

variable (S : SmoothHomogeneousPresentation) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem normalized_coordinate_mem {F : Type} [Field F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F)
    (hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A) (j : Fin N) (l : Fin (S.r + 1)) : exi_109 S θ lam y j l ∈ z.A := by
  by_cases h0 : y (j, l) = 0
  · have h : exi_109 S θ lam y j l = 0 := Subtype.ext h0
    rw [h]
    exact zero_mem _
  · have h := hx (Fintype.equivFin _ (some (.inr (j, l)))).succ
    convert h using 1
    apply Subtype.ext
    simp [exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, theta_coordinate_products, exi_109, h0]

theorem exceptional_theta_specialization (g : ℕ) (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (homogeneous_pred : ∀ i, Exceptional_1 g fun _ : Unit => lam i) {F : Type} [Field F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F)
    (h_loc_5377 : theta_product_generator S θ lam y hθ ∈ z.A) (h_le_1116 : ∀ ia, theta_product_generator_1 S θ lam y ia ∈ z.A)
    (q : Option (Fin p × Fin S.ω.g)) :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded_1 g μ ∧ aeval (fun _ => theta_point_coordinates S θ lam y hθ z q) μ = 0 := by
  obtain ⟨_, hD, -⟩ := hS
  rcases q with _ | ia
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hD.2.1
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => theta_product_generator S θ lam y hθ) μ = 0 := by
      apply Subtype.val_injective
      rw [coe_aeval_intermediate_field (gen (theta_coordinate_products θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (theta_product_generator S θ lam y hθ)) μ = 0
    rw [← (place_aeval z _ (fun _ => h_loc_5377) μ).2, hc, place_val_zero]
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := homogeneous_pred ia
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => theta_product_generator_1 S θ lam y ia) μ = 0 := by
      apply Subtype.val_injective
      rw [coe_aeval_intermediate_field (gen (theta_coordinate_products θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => lam ia) (algebraMap S.E C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (theta_product_generator_1 S θ lam y ia)) μ = 0
    rw [← (place_aeval z _ (fun _ => h_le_1116 ia) μ).2, hc, place_val_zero]

theorem theta_coordinate_specialization (g : ℕ) (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (o : Fin N → Fin (S.r + 1)) (hy : ∀ j, S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l))) {F : Type} [Field F]
    [NumberField F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F) (h_loc_5377 : theta_product_generator S θ lam y hθ ∈ z.A)
    (hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (exi_109 S θ lam y j b) ≠ 0) (l : Fin (S.r + 1)) (hl : l ∈ S.ω.Λ b) :
    z.val (exi_109 S θ lam y j l) ≠ 0 := by
  obtain ⟨_, hD, -⟩ := hS
  have hρ := hD.2.2.2.2.2.2.1
  have hxA : ∀ l, exi_109 S θ lam y j l ∈ z.A := normalized_coordinate_mem S θ lam y z hx j
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis ℚ S.k := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have scaled_root_bound : Polynomial.aeval (z.val (theta_product_generator S θ lam y hθ)) (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval (z.val (theta_product_generator S θ lam y hθ)) (minpoly ℚ θ) = 0
    obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ θ)
    have h_loc_19473 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
    have one_sub_commutes_ad : Polynomial.aeval (theta_product_generator S θ lam y hθ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 := by
      apply Subtype.val_injective
      have h1 := Polynomial.aeval_algHom_apply ((gen (theta_coordinate_products θ lam y)).val : gen (theta_coordinate_products θ lam y) →+* C).toIntAlgHom
        (theta_product_generator S θ lam y hθ) (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      have h2 := Polynomial.aeval_algHom_apply (algebraMap S.k C).toIntAlgHom θ
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      rw [h_loc_19473, map_zero] at h2
      exact h1.symm.trans h2
    have hQz := (place_aeval_int z h_loc_5377
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))).2
    rw [one_sub_commutes_ad, place_val_zero] at hQz
    have h3 := hQz.symm
    rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, ← algebraMap_smul ℚ d (minpoly ℚ θ), map_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by simpa using nonZeroDivisors.ne_zero hd)
  letI : Algebra S.k F := (pb.lift _ scaled_root_bound).toRingHom.toAlgebra
  have hσ : algebraMap S.k F θ = z.val (theta_product_generator S θ lam y hθ) := pb.lift_gen _ scaled_root_bound
  have house_zero_2 : ∀ i, aeval (fun l => z.val (exi_109 S θ lam y j l)) (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, -, hq⟩ := hρ i
    have wed_100 := place_aeval z (fun o : Option (Fin (S.r + 1)) => o.elim (theta_product_generator S θ lam y hθ) (exi_109 S θ lam y j))
      (by rintro (_ | l); exacts [h_loc_5377, hxA l]) q
    have h0 : aeval (fun o : Option (Fin (S.r + 1)) => o.elim (theta_product_generator S θ lam y hθ) (exi_109 S θ lam y j)) q = 0 := by
      apply Subtype.val_injective
      rw [coe_aeval_intermediate_field (gen (theta_coordinate_products θ lam y))]
      have h := (hy j).2.2 i
      rw [← hq, aeval_specialise] at h
      refine (aeval_congr (fun o => ?_) q).trans h
      cases o <;> rfl
    rw [← hq, aeval_specialise, hσ]
    refine (aeval_congr (fun o => ?_) q).trans (wed_100.2.symm.trans (by rw [h0, place_val_zero]))
    cases o <;> rfl
  have combine_arithmetic_bounds : Interior_1 S.ω.Λ (fun l => z.val (exi_109 S θ lam y j l)) := by
    refine ⟨o j, (hy j).1, ?_⟩
    have h1 : exi_109 S θ lam y j (o j) = 1 := Subtype.ext (hy j).2.1
    simp only [h1, val_100]
    exact one_ne_zero
  exact S.ω.unit F _ house_zero_2 combine_arithmetic_bounds b hb l hl

private theorem theta_product_field_bound (g : ℕ) (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    {F : Type} [Field F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F)
    (hA : ∀ t ∈ specialization_at_marked_point S θ lam y hθ n aev_100, t ∈ z.A) (hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (exi_109 S θ lam y j b) ≠ 0) (i : Fin p) (l : Fin (S.r + 1)) :
    ∃ qs : Fin S.ω.g → MvPolynomial (Option (Fin (S.r + 1))) ℤ, (∀ a, Bounded_1 g (qs a)) ∧
      z.val (theta_product_generator_2 S θ lam y hθ j b i l) = ∑ a, theta_point_coordinates S θ lam y hθ z (some (i, a)) *
        aeval (fun o : Option (Fin (S.r + 1)) => o.elim (theta_point_coordinates S θ lam y hθ z none)
          fun m => z.val (exi_109 S θ lam y j m) / z.val (exi_109 S θ lam y j b)) (qs a) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hc : ∀ a, ∃ q, Bounded_1 g q ∧ GeneratedCotangent_1.specialise_1 θ q = S.ω.c a b l :=
    fun a => hD.2.2.2.2.2.2.2 a b l
  choose qs hqs using hc
  refine ⟨qs, fun a => (hqs a).1, ?_⟩
  have hxA : ∀ m, exi_109 S θ lam y j m ∈ z.A := normalized_coordinate_mem S θ lam y z hx j
  have h_loc_14464 : ∀ m, thr_101 S θ lam y j b m 0 ∈ z.A := fun m => hA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b, m, 0))))))))
  have h_loc_24499 : theta_product_generator S θ lam y hθ ∈ z.A := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have h_loc_10252 : ∀ ia, theta_product_generator_1 S θ lam y ia ∈ z.A := fun ia => hA _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia))))
  have hpb : exi_109 S θ lam y j b ≠ 0 := fun h => hb (by rw [h, place_val_zero])
  have h_loc_24867 : ∀ m, thr_101 S θ lam y j b m 0 = exi_109 S θ lam y j m / exi_109 S θ lam y j b := fun m => by
    simp [thr_101]
  have h_loc_24748 : ∀ m, z.val (thr_101 S θ lam y j b m 0) =
      z.val (exi_109 S θ lam y j m) / z.val (exi_109 S θ lam y j b) := by
    intro m
    refine eq_div_of_mul_eq hb ?_
    rw [← residue_congr_mul z (h_loc_14464 m) (hxA b), h_loc_24867, div_mul_cancel₀ _ hpb]
  let ex : Option (Fin (S.r + 1)) → gen (theta_coordinate_products θ lam y) :=
    fun o => o.elim (theta_product_generator S θ lam y hθ) fun m => thr_101 S θ lam y j b m 0
  have h_mem_1661 : ∀ o, ex o ∈ z.A := by
    rintro (_ | m)
    exacts [h_loc_24499, h_loc_14464 m]
  have local_valuation_transfer_of_variable_family : theta_product_generator_2 S θ lam y hθ j b i l = ∑ a, theta_product_generator_1 S θ lam y (i, a) * aeval ex (qs a) := by
    apply Subtype.val_injective
    show ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) = _
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, coe_aeval_intermediate_field (gen (theta_coordinate_products θ lam y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (hqs a).2, aeval_specialise]
    refine congrArg₂ (· * ·) rfl (aeval_congr (fun o => ?_) _)
    cases o with
    | none => rfl
    | some m => simp [ex, thr_101, exi_109]
  rw [local_valuation_transfer_of_variable_family, place_val_linear_combination z _ _ fun a _ => mul_mem (h_loc_10252 _) (place_aeval z ex h_mem_1661 _).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [residue_congr_mul z (h_loc_10252 _) (place_aeval z ex h_mem_1661 _).1, (place_aeval z ex h_mem_1661 _).2]
  refine congrArg₂ (· * ·) rfl (aeval_congr (fun o => ?_) _)
  cases o with
  | none => rfl
  | some m => exact h_loc_24748 m

theorem theta_monomial_specialization (g : ℕ) (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F)
    (hA : ∀ t ∈ specialization_at_marked_point S θ lam y hθ n aev_100, t ∈ z.A) (hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (exi_109 S θ lam y j b) ≠ 0) (v : InfinitePlace F)
    (log_height_rat_cast_le_1 : ∀ l, v (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    v (z.val (theta_product_generator_2 S θ lam y hθ j b i l)) ≤
      S.ω.g * 2 ^ g * tuple_max_one_pow_prod (fun x => v x) g (theta_point_coordinates S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := theta_product_field_bound S θ lam y g hS hθ n aev_100 z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (v (theta_point_coordinates S θ lam y hθ z none)) := le_max_left _ _
  refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2 ^ g * tuple_max_one_pow_prod (fun x => v x) g (theta_point_coordinates S θ lam y hθ z)) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [map_mul]
    refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
      (abs_aeval_le_of_bounded v (qs a) (hqs a) _ hT ?_) (apply_nonneg v _) (by positivity)).trans ?_
    · rintro (_ | m)
      · exact le_max_right _ _
      · exact (log_height_rat_cast_le_1 m).trans hT
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pair_product_le_full_product (fun x => v x) g _ (Option.some_ne_none _))
        (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem theta_product_specialization (g : ℕ) (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F)
    (hA : ∀ t ∈ specialization_at_marked_point S θ lam y hθ n aev_100, t ∈ z.A) (hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (exi_109 S θ lam y j b) ≠ 0) (w : FinitePlace F)
    (log_height_rat_cast_le_1 : ∀ l, w (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    w (z.val (theta_product_generator_2 S θ lam y hθ j b i l)) ≤ tuple_max_one_pow_prod (fun x => w x) g (theta_point_coordinates S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := theta_product_field_bound S θ lam y g hS hθ n aev_100 z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (w (theta_point_coordinates S θ lam y hθ z none)) := le_max_left _ _
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ (polynomial_family_bound_nonneg _ g _) fun a _ => ?_
  rw [map_mul]
  refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
    (abs_aeval_le_of_bounded_1 w (qs a) (hqs a) _ hT ?_) (apply_nonneg w _) (by positivity)).trans
    (pair_product_le_full_product (fun x => w x) g _ (Option.some_ne_none _))
  rintro (_ | m)
  · exact le_max_right _ _
  · exact (log_height_rat_cast_le_1 m).trans hT

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
