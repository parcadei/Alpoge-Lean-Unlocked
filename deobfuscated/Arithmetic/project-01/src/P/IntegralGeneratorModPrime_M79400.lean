import P.FinrankAdjoinLeCardOfGaloisLabels_M48709
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial Filter E291425 Matrix PolynomialDifferentials_2
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
noncomputable section
variable {κ : Type} [Field κ]

theorem PolynomialDifferentials_2.realization_order_pos {m : ℕ} {ι : Fin 3 → GeneratedDegreeBound κ 1} {q : GeneratedDegreeBound κ 2} (h : IntegralFieldRealization m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (is_unit_at_iff_valuation_eq_one.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem PolynomialDifferentials_2.realization_degree_le {f : DifferentialLieComparison κ 2} {b m ι q} {φ : ℕ → DifferentialLieComparison κ 1} (h : BoundedRealizationChain f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).common_zero_eq_zero 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← eval_bind_2]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (realization_order_pos p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem PolynomialDifferentials_2.exists_coordinate_limit {φ : ℕ → DifferentialLieComparison κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : DifferentialLieComparison (coordinate_subspace_1 κ) 1, ∀ i, TwoPointTestFunction (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := eventually_eq_of_finite (.of_forall h)
  choose F a using fun i => exists_ultralimit_functional (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (isolated_zero_iff_eventually a).2 (.of_forall fun n => (φ n).common_zero_eq_zero)⟩, a⟩
def PolynomialDifferentials_2.exists_ultraproduct_field_maps (kt : Subfield κ) : Subfield (coordinate_subspace_1 κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem PolynomialDifferentials_2.ultraproduct_mem_of_eventually_mem {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in IntermediateFieldHeight, s n ∈ kt) : π s ∈ exists_ultraproduct_field_maps kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, proj_eq_iff_eventually_eq.2 hr⟩
theorem PolynomialDifferentials_2.filtered_span_transfer {kt : Subfield κ} (h : filtered_span_condition kt) : filtered_span_condition (exists_ultraproduct_field_maps kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := projection_surjective c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (coordinate_subspace_1 κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (coordinate_subspace_1 κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine ultraproduct_mem_of_eventually_mem (((pi_ne_zero_iff_eventually_ne_zero.1 a).and (projection_zero_iff_eventually_zero.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem PolynomialDifferentials_2.integral_generator_mod_prime (ι : Fin 3 → GeneratedDegreeBound κ 1) (t : Fin 2 → κ) : field_range_le_of_ratios_generate ι t = fun i => eval t (ι i) := by
  funext i
  rw [field_range_le_of_ratios_generate, aeval_eq_eval]
theorem PolynomialDifferentials_2.generated_degree_comparison [IsAlgClosed κ] [CharZero κ] (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) {f : DifferentialLieComparison κ 2} {m} {ι : Fin 3 → GeneratedDegreeBound κ 1} {q} {Y : Set (polynomial_jacobian_condition_1 → κ)}
    (p : IntegralFieldRealization m ι q) (mixed_anticommutator_eq_scaled_delta : ∀ z ∈ Y, z ∘ .inl = field_range_le_of_ratios_generate ι (z ∘ .inr)) (y2 : ∀ G : GeneratedDegreeBound κ 1, CommonFormallyEtaleHypersurfaceChart G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : differential_locus_condition f Y) {l : ℕ} {ψ : DifferentialLieComparison κ 1} {R : Finset (MvPolynomial polynomial_jacobian_condition_1 κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : InvariantPolynomialCorrespondence f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, IsSymplecticLatticeComparison R (field_range_le_of_ratios_generate ι t) (M *ᵥ t)) {P : MvPolynomial polynomial_jacobian_condition_1 κ} (hP : P ∈ R)
    {G : GeneratedDegreeBound κ 2} (g1 : CommonFormallyEtaleHypersurfaceChart G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial polynomial_jacobian_condition_1 κ, (∀ i, bidegree_condition_3 (A i) (0, 1)) ∧
      ∀ (z : polynomial_jacobian_condition_1 → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : polynomial_jacobian_condition_1)
  have h3 : ∀ z ∈ Y, IsSymplecticLatticeComparison R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), mixed_anticommutator_eq_scaled_delta z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((homogeneous_descent_of_ratio_generation κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous hh ne).1
    have w := a z hz s P hP
    rw [mixed_anticommutator_eq_scaled_delta z hz, integral_generator_mod_prime, aeval_eq_eval] at w
    rw [eval_bind_2, g2] at u
    exact u w
  · obtain ⟨H, hH, scaled_pairing_coeff_square_bound⟩ : ∃ H : GeneratedDegreeBound κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← scaled_pairing_coeff_square_bound, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [scaled_pairing_coeff_square_bound, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem cartier_of_monomial_formula : product_dimension_of_stabilizer_lift := by
  intro homogeneous_descent_of_ratio_generation κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (coordinate_subspace_1 κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have algebraic_relation_of_cofinite_specializations : ∀ {τ : Type} (G : MvPolynomial τ κ), TwoPointTestFunction (fun _ => G) (map (algebraMap κ (coordinate_subspace_1 κ)) G) := TwoPointTestFunction.const
  have polynomial_intertwine_of_linear : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (algebraic_relation_of_cofinite_specializations G).eval y
  choose m' m1 dot_product_singleton_words using fun j => eventually_eq_of_finite (m := fun n => m (n + j)) (.of_forall fun n => (h.differential_span_of_derivation_stability.pr _).1)
  choose ι' q' p1 p2 projection_eq_of_bracket_eq_zero using fun j => exists_two_point_realization (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((dot_product_singleton_words j).mono fun n e => e ▸ (h.differential_span_of_derivation_stability.pr _).2)
  choose φ' f1 using fun j => exists_coordinate_limit (φ := fun n => φ (n + j)) fun n => realization_degree_le h.differential_span_of_derivation_stability _
  have fin : ∀ G : GeneratedDegreeBound κ 2, (∀ᶠ n in IntermediateFieldHeight, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (finite_prime_indices_dvd (fun n => (h.differential_span_of_derivation_stability.pr n).2.prime) h.ne ne) d
  have h_loc_2365 : ∀ t : ℕ → Fin 2 → κ, field_range_le_of_ratios_generate (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => field_range_le_of_ratios_generate (ι n) (t n) i :=
    fun t => by simp only [integral_generator_mod_prime]; exact funext fun i => (p2 0 i).eval t
  refine ⟨coordinate_subspace_1 κ, _, ofl_100, _, exists_ultraproduct_field_maps kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, filtered_span_transfer hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((projection_eq_of_bracket_eq_zero 0).galois_prime_set_estimate (algebraic_relation_of_cofinite_specializations G) d), fun l Z analytic_at_of_local_condition z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype t t' t0 a => ?_,
    fun l ψ R M h_le_7004 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.differential_span_of_derivation_stability.step
    exact ⟨π fun n => c (n + j), fun i => ((TwoPointTestFunction.is_homogeneous_bind_bihomogeneous (f1 j) (p2 (j + 1) i)).eq ((TwoPointTestFunction.C _).mul (TwoPointTestFunction.is_homogeneous_bind_bihomogeneous (p2 j)
      (algebraic_relation_of_cofinite_specializations (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact ultraproduct_mem_of_eventually_mem (.of_forall fun n => h.exists_small_power_specialization _ i α)
  · choose r hr using fun x : exists_ultraproduct_field_maps kt => x.2
    rw [show (Subtype.val : exists_ultraproduct_field_maps kt → coordinate_subspace_1 κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      polynomial_intertwine_of_linear fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((projection_zero_iff_eventually_zero.1 a).and (pi_ne_zero_iff_eventually_ne_zero.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := exists_coordinate_representatives t
    obtain ⟨t', rfl⟩ := exists_coordinate_representatives t'
    simp only [h_loc_2365, polynomial_intertwine_of_linear, projection_zero_iff_eventually_zero, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (aut_100.not.1 t0))).mono fun n u =>
      h.one n l Z analytic_at_of_local_condition z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (proj_eq_iff_eventually_eq.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := h_le_7004.exists_polynomial_witness_2 P hP
    choose N hN using fun i k => projection_surjective (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, pi_ne_zero_iff_eventually_ne_zero] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : GeneratedDegreeBound κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [eval_bind_2]
      congr 2
      funext i
      cases i <;> simp
    have symmetric_shear_conjugation : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : GeneratedDegreeBound κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (homogeneous_bind_of_weighted hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) symmetric_shear_conjugation).1
    have a' : ∀ᶠ n in IntermediateFieldHeight, ∀ t, ∀ P' ∈ R, eval (Sum.elim (field_range_le_of_ratios_generate (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      integral_matrix_hypotheses_forall fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← projection_zero_iff_eventually_zero, ← polynomial_intertwine_of_linear fun n => Sum.elim (field_range_le_of_ratios_generate (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', h_loc_2365]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact symmetric_shear_conjugation (fin _ ((hM.and a').mono fun n u => generated_degree_comparison homogeneous_descent_of_ratio_generation (h.differential_span_of_derivation_stability.pr n).2 (h.balancing_of_weighted_automorphy n).1 (h.balancing_of_weighted_automorphy n).2 (h.fx n) h_le_7004
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end AlgebraicCoordinates_1.admissible_local_sections
