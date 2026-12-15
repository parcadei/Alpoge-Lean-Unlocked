import P.PointTransferHypotheses_M36082
import P.AevalScaledAlgebraMapOfHomogeneous_M69612
import P.DifferentialsOfMaximalIdealGenerators_M01861
import P.ExistsHomogeneousOfTotalDegreeLe_M77112
import P.ExistsIntegralPolynomialRelation_M66268

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1

namespace w_arith.dyadic_derivation_condition.AlgebraicSubstructure

open Ramification_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem modular_model_succ_zero {p : ℕ} (m : ℕ) (τ : Fin p → K) : exists_joint_modular_model k m τ 0 = 0 :=
  zero_smul _ _

theorem modular_model_smul {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • exists_joint_modular_model k m τ b = exists_joint_modular_model k m τ (a * b) :=
  smul_smul _ _ _

theorem lifted_basis_valuation_condition (Y : ProjectiveImageCriterion k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (projective_graded_equations Y).finite_parameter_condition T y :=
  fun _ _ j => j.elim0

theorem point_character_smul (Y : ProjectiveImageCriterion k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : point_character_compatible Y y) {c : F} (hc : c ≠ 0) : point_character_compatible Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG h_ne_zero_1114 => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [aeval_scaled_algebra_map_of_homogeneous hG, hy.2 G e hG h_ne_zero_1114, mul_zero]

theorem projective_image_of_covering_coordinates {V : HomogeneousPrimeIdeal k} (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.bombieri_lang_data) = V.exists_geometric_bound_of_generators (ι j) / V.exists_geometric_bound_of_generators (ι 0)) (hc : V.exists_geometric_bound_of_generators (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.DifferentialGenericPoint y) : point_character_compatible Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH h_loc_17913 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have h_loc_15161 : X i ∉ V.ideal := fun h_loc_15161 => hi (by simpa using hy.2 _ h_loc_15161)
    obtain ⟨j, rfl⟩ := hsurj i h_loc_15161
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((projective_image_homogeneous_test V Y ι hx hc hH).1 h_loc_17913)

theorem regular_pluriform_independent_ratios (hFI : point_transfer_valuation_condition) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : ProjectiveImageCriterion k K) (Δ : GradedEquationFamily Y) {n m : ℕ} (hn : 0 < n) (trace_bound_of_entry_bounds : HasTrdeg_1 k K n)
    (ω : Fin (n + 1) → PluriForm_1 k K n m) (hind : IndependentRatios_1 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.plane_parametrization_condition O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ point_character_compatible Y r ∧ aeval r G ≠ 0 ∧ Δ.finite_parameter_condition T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := trace_bound_of_entry_bounds
  obtain ⟨h_loc_968, g, hg, h_le_6218⟩ := hind
  obtain ⟨f₀, hf₀⟩ := exists_pluriform_coordinate hs m (ω 0)
  have h_ne_zero_318 : f₀ ≠ 0 := by
    rintro rfl
    exact h_loc_968 (hf₀.trans (modular_model_succ_zero _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have ten_101 : ∀ i, ω i = exists_joint_modular_model k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [h_le_6218, hf₀, modular_model_smul]
      rfl
  have hlo_133 : Δ.projective_tuple_condition_1 m s f := by
    refine ⟨hn, ?_, fun i O hO => (ten_101 i) ▸ hreg i O hO⟩
    have h : (fun i => exists_joint_modular_model k m s (f i)) = ω := funext fun i => (ten_101 i).symm
    rw [h]
    exact ⟨h_loc_968, g, hg, h_le_6218⟩
  obtain ⟨Q, P, hQ, hP⟩ := exists_common_denominator_of_log_height Y f
  have h_loc_13041 : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q h_le_3097 hqv using fun i => exists_homogeneous_of_total_degree_le (P i) (h_loc_13041 i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨h_le_3097 i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, polynomial_coordinate_error, h_loc_23757, h_ne_zero_1114, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk hlo_133 hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero h_ne_zero_318 hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R h_arg_8002 h_arg_13052 using fun j : Fin (Y.M + 1) => exists_integral_polynomial_relation hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have h_le_3096 : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => exists_polynomial_nonvanishing ((R j).coeff l) (h_le_3096 j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have lattice_period_condition_holds : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have h_loc_17401 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have h_loc_13494 : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [lattice_period_condition_holds j K Y.x hP0, hgx, h_arg_13052 j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [h_loc_17401 j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (h_arg_8002 j)
  obtain ⟨dedekind_prime_index, h_loc_9690, h_arg_8465⟩ := exists_homogeneous_of_total_degree_le W le_rfl
  refine ⟨G * dedekind_prime_index, _, h_loc_23757.mul h_loc_9690, by rw [map_mul, h_arg_8465 _ Y.x Y.x_zero]; exact mul_ne_zero h_ne_zero_1114 hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => finite_homogeneous_fiber fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, h_le_6827, h_loc_1135⟩
  rw [map_mul, h_arg_8465 _ r hr0] at h_le_6827
  have h_loc_1937 := right_ne_zero_of_mul h_le_6827
  simp only [W, map_mul, map_prod] at h_loc_1937
  have h_loc_13194 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul h_loc_1937
  have h_lt_1324 : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h_loc_1937) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul h_le_6827, h_loc_1135, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ h_loc_13194
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply h_lt_1324 j
    rw [h_loc_17401 j F r h_loc_13194]
    exact mul_eq_zero_of_right _ h1
  · have h1 := relation_of_aeval_eq_zero Y hr hr0 (h_loc_13494 j)
    rw [lattice_period_condition_holds j F r h_loc_13194] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h_loc_13194)

theorem exists_homogeneous_denominator (hFI : point_transfer_valuation_condition) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : ProjectiveImageCriterion k K) {n : ℕ} (hn : 0 < n) (hgt : field_extension_degree_condition_1 k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ point_character_compatible Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨trace_bound_of_entry_bounds, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, h_ne_zero_1114, hfin⟩ := regular_pluriform_independent_ratios hFI hk Y (projective_graded_equations Y) hn trace_bound_of_entry_bounds ω hind
    fun i O hO => plane_parameter_condition_of_multipliers Y O (hreg i O hO)
  exact ⟨G, e, hG, h_ne_zero_1114, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, lifted_basis_valuation_condition Y ∅ r⟩⟩

end w_arith.dyadic_derivation_condition.AlgebraicSubstructure

namespace w_arith.dyadic_derivation_condition

open AlgebraicSubstructure Ramification_1

theorem valuation_restriction_bound_2 : point_transfer_valuation_product_condition := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := exists_local_uniform_crt V
  have hc0 : V.exists_geometric_bound_of_generators (ι 0) ≠ 0 := (coordinate_eq_zero_iff_mem V _).not.2 (hι 0)
  obtain ⟨G, e, hG, h_ne_zero_1114, hfin⟩ := exists_homogeneous_denominator hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (projective_image_homogeneous_test V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact h_ne_zero_1114 h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have eva_108 : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, h_loc_22605⟩, rfl⟩
    obtain ⟨hy0, h_loc_24887⟩ := eva_108 x h_loc_22605
    refine ⟨inv_mul_cancel₀ hy0, point_character_smul Y (projective_image_of_covering_coordinates Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [aeval_scaled_algebra_map_of_homogeneous hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) h_loc_24887
  · rintro x ⟨hxV, h_loc_22605⟩ x' ⟨h_mem_206, h_arg_8537⟩ hxx'
    have hy0 := (eva_108 x h_loc_22605).1
    have h_loc_1219 := (eva_108 x' h_arg_8537).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have h_loc_21736 := h_mem_206.2 _ hi
      rw [aeval_X] at h1 h_loc_21736
      rw [h1, h_loc_21736, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end w_arith.dyadic_derivation_condition
