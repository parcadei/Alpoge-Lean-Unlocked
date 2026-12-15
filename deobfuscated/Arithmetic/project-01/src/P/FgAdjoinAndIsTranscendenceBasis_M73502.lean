import P.AnalyticGroupCoordinatesAtOne_M68290
import P.IsIntegralOfPrimeLocalTests_M27245
import P.FieldRangeLeOfRatiosGenerate_M66428
import P.ProjectiveGeneratorsTrdegBound_M11245
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.G
open MvPolynomial hiding funext
open SmoothHypersurfaces_1 ProjectiveVarieties_1.GeneralTypeCase_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.B.AdjointGeneratingTriple
namespace AdjointGenerators
variable {K R : Type} [Field K] [Field R] [Algebra K R] {n N : ℕ} {V : ValuationSubring R} (D : Fin n → Derivation K R R)

theorem valuation_det_le_of_span {y : Fin N → R} {u : Fin n → R} (h : ∀ i, exists_monic_division_degree_bound D (u i) ∈ Submodule.span V (Set.range fun k => exists_monic_division_degree_bound D (y k)))
    {γ : V.ValueGroup} (hγ : ∀ S : Fin n → Fin N, V.valuation (Matrix.of fun a b => D a (y (S b))).det ≤ γ) :
    V.valuation (Matrix.of fun a b => D a (u b)).det ≤ γ := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun V).1 (h i)
  have e : (Matrix.of fun a b => D a (u b)).det =
      ∑ S : Fin n → Fin N, (∏ b, (t b (S b) : R)) * (Matrix.of fun a b => D a (y (S b))).det := by
    have : ∀ a b, D a (u b) = ∑ k, (t b k : R) * D a (y k) := fun a b => by
      have := congrFun (ht b) a
      rw [Finset.sum_apply] at this
      exact this.symm
    simp only [Matrix.det_apply', Matrix.of_apply, this, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
      Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [e]
  refine V.valuation.map_sum_le fun S _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun b _ => (t b (S b)).2))).trans (hγ S)

def fg_adjoin_and_is_transcendence_basis (o : Over K V) (M : Submodule V (Fin n → R)) : Subalgebra K R where
  carrier := {a | a ∈ V ∧ exists_monic_division_degree_bound D a ∈ M}
  mul_mem' := fun {a b} p q => ⟨mul_mem p.1 q.1, (funext fun k => (D k).leibniz a b :
    exists_monic_division_degree_bound D (a * b) = (⟨a, p.1⟩ : V) • exists_monic_division_degree_bound D b + (⟨b, q.1⟩ : V) • exists_monic_division_degree_bound D a) ▸ M.add_mem (M.smul_mem _ q.2) (M.smul_mem _ p.2)⟩
  add_mem' := fun {a b} p q => ⟨add_mem p.1 q.1, (funext fun k => map_add (D k) a b :
    exists_monic_division_degree_bound D (a + b) = exists_monic_division_degree_bound D a + exists_monic_division_degree_bound D b) ▸ M.add_mem p.2 q.2⟩
  algebraMap_mem' c := ⟨o c, (funext fun k => (D k).map_algebraMap c : exists_monic_division_degree_bound D (algebraMap K R c) = 0) ▸ M.zero_mem⟩

theorem prime_quotient_substitution_relations (o : Over K V) (M : Submodule V (Fin n → R)) : valuation_compatible_subalgebra (fg_adjoin_and_is_transcendence_basis D o M) V := fun a p => ⟨p.1, fun e =>
  have i : a⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  ⟨i, (funext fun k => (D k).leibniz_inv a : exists_monic_division_degree_bound D a⁻¹ = (-(⟨a⁻¹, i⟩ : V) ^ 2) • exists_monic_division_degree_bound D a) ▸ M.smul_mem _ p.2⟩⟩

theorem derivation_frame_base_change {m : ℕ} {g : R} (h : ∀ O : ValuationSubring R, Over K O → UniformBounds_1.EtaleSolution D O m g 1) : GT.Regular_1 D m g := fun O _ o => by
  obtain ⟨u, a, b⟩ := h O o
  rw [one_mul, ← map_pow] at b
  obtain ⟨c, e⟩ := (O.valuation_le_iff _ _).1 b
  exact ⟨c, fun i => ⟨u i, a i⟩, e.symm⟩

theorem exists_quartic_duplication_matrix (opposite_eigenvalues_mul_eq_one : CoordinateFrameHypotheses) {x y : Fin N → R} (l₀ : Fin N) (x0 : x ≠ 0) (frame_residual : ∀ l, y l ≠ 0)
    (hr : ∀ i j, x i / x j = y i / y j) {g : R} (symmetric_shear_conjugation : g ≠ 0) {a b : ℕ} (a0 : 0 < a) {z : Fin n → R} (f : UniformBounds_1.OrthogonalTripotentDecomposition z D)
    (weierstrass_invariants_and_torsion_mem : ∀ i j, GT.Regular_1 D a (y i ^ b * y j / g))
    (cc : ∀ O : ValuationSubring R, Over K O → ∀ l, (∀ j, y j / y l ∈ O) → ∀ S : Fin n → Fin N,
      O.valuation (Matrix.of fun i j => D i (y (S j) / y l)).det ^ a ≤ O.valuation (y l ^ b * y l / g)) :
    ∃ (r : ℕ) (ψ : Fin r → R), Generate_1 K n x ψ ∧ SameModel_1 K x ψ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin (N * N) → R, ∀ i j, ψ (finProdFinEquiv (i, j)) = y i ^ b * y j / g :=
    ⟨fun q => y (finProdFinEquiv.symm q).1 ^ b * y (finProdFinEquiv.symm q).2 / g, fun i j => by
      simp only [Equiv.symm_apply_apply]⟩
  have p0 : ∀ i j, ψ (finProdFinEquiv (i, j)) ≠ 0 := fun i j =>
    hψ i j ▸ div_ne_zero (mul_ne_zero (pow_ne_zero _ (frame_residual i)) (frame_residual j)) symmetric_shear_conjugation
  have definable_coordinate_bounds : ∀ i j l, ψ (finProdFinEquiv (i, j)) / ψ (finProdFinEquiv (l, l)) = (y i / y l) ^ b * (y j / y l) := fun i j l => by
    have := frame_residual l
    rw [hψ, hψ, div_pow]
    field_simp
  refine ⟨N * N, ψ, ⟨z, D, a, f.tb, Matrix.ext fun i j => (f.dual i j).trans Matrix.one_apply.symm, a0,
    finProdFinEquiv.surjective.forall.2 fun q => (hψ q.1 q.2).symm ▸ weierstrass_invariants_and_torsion_mem q.1 q.2, fun O o => ?_⟩, fun O o => ?_⟩
  all_goals
    obtain ⟨B, e, mollify_support_and_fderiv, ⟨l, analytic_at_of_local_condition, m⟩, lw⟩ := opposite_eigenvalues_mul_eq_one N K R x O x0 o
    obtain ⟨combine_algebra_blocks, le⟩ := lw l analytic_at_of_local_condition
    simp only [hr] at m combine_algebra_blocks le
  · refine ⟨finProdFinEquiv (l, l), fun u hu => ?_⟩
    have : Nonempty (Fin N) := ⟨l⟩
    obtain ⟨S, homogeneous_relation_matrix⟩ := Finite.exists_max fun S : Fin n → Fin N => O.valuation (Matrix.of fun i j => D i (y (S j) / y l)).det
    have k := le (fg_adjoin_and_is_transcendence_basis D o (Submodule.span O (Set.range fun k => exists_monic_division_degree_bound D (y k / y l)))) (prime_quotient_substitution_relations D o _) fun j =>
      ⟨m j, Submodule.subset_span ⟨j, rfl⟩⟩
    rw [hψ]
    exact (pow_le_pow_left' (valuation_det_le_of_span D (y := fun k => y k / y l) (fun i => (k (e.ge (hu i))).2) homogeneous_relation_matrix) a).trans (cc O o l m S)
  · obtain ⟨B', e', h_loc_9589, -, lw'⟩ := opposite_eigenvalues_mul_eq_one _ K R ψ O (fun z => p0 l₀ l₀ (congrFun z _)) o
    obtain ⟨mb', le'⟩ := lw' _ (p0 l l)
    rw [← e, ← e']
    refine congrArg _ (le_antisymm (le B' h_loc_9589 fun j => ?_) (le' B mollify_support_and_fderiv (finProdFinEquiv.surjective.forall.2 fun q => ?_)))
    · have := mb' (finProdFinEquiv.surjective.forall.2 fun q => (definable_coordinate_bounds q.1 q.2 l).symm ▸ mul_mem (pow_mem (m _) _) (m _))
        (finProdFinEquiv (l, j))
      rwa [definable_coordinate_bounds, div_self (frame_residual l), one_pow, one_mul] at this
    · exact (definable_coordinate_bounds q.1 q.2 l).symm ▸ mul_mem (pow_mem (combine_algebra_blocks m _) _) (combine_algebra_blocks m _)

end AdjointGenerators

theorem general_type_of_valued_coordinates : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point → GeneralTypeCase_1.shafarevich_variety_condition := by
  intro o opposite_eigenvalues_mul_eq_one _ N n d a b K _ _ I a0 exi_122 M
  have cont_diff_at_smul_fderiv_apply := ((o.exists_bihomogeneous_coordinates N n K I).1 d a b M).1
  refine ⟨cont_diff_at_smul_fderiv_apply, M.cut, fun R _ _ x f => ?_⟩
  obtain ⟨J, _, G, h, rfl⟩ := C.MonomialCoordinates.exists_polynomial_relations_of_integral M.cut
  have exists_symplectic_action_with_shift : n + 1 ≤ N := ((o.exists_bihomogeneous_coordinates N n K _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance
  have x0 : ∀ l, x l ≠ 0 := fun l z => by
    obtain ⟨P, -, p, q⟩ := M.integral K (RingHom.id K)
    have m := Ideal.mem_map_of_mem (map (RingHom.id K)) ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
    rw [map_X] at m
    exact X_ne_zero l (q (X l) ((p _).2 fun _ => ⟨0, by rwa [pow_zero, one_mul]⟩) (isHomogeneous_X K l))
  obtain ⟨l⟩ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin N → R, y = (x l)⁻¹ • x := ⟨_, rfl⟩
  have i0 := inv_ne_zero (x0 l)
  have frame_residual : ∀ i, y i ≠ 0 := fun i => hy ▸ mul_ne_zero i0 (x0 i)
  have hl : y l = 1 := hy ▸ inv_mul_cancel₀ (x0 l)
  have hr : ∀ i j, x i / x j = y i / y j := fun i j => hy ▸ (mul_div_mul_left _ _ i0).symm
  have hS : ∀ (P : is_polynomial_map N K) (m : ℕ), P.IsHomogeneous m → (IsSaturated_1 (gen G) P ↔ aeval y P = 0) := fun P m k => by
    refine (f.1 P m k).trans ?_
    rw [hy, aeval_def, aeval_def, ProjectiveDerivations.eval_weighted_homogeneous_scale _ _ _ k, mul_eq_zero_iff_left (pow_ne_zero _ i0)]
  have ht : IntermediateField.adjoin K (Set.range y) = ⊤ := top_le_iff.1 (f.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, rfl⟩
    exact (hr i j).symm ▸ div_mem (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩) (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩))))
  obtain ⟨e, γ, hγ⟩ := M.canonical
  have hγ' := ((o.sat N K (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := ProjectiveDerivations.exists_integer_basis_of_coeff_bound (n := n) o.sat o.gen o.smooth_hypersurface_condition_1 o.derive y l hl G h hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ y hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.smooth_hypersurface_condition_1 K R).2.1 n _ hb.1
  have p : DifferentialGenericPoint G l S y D := ⟨⟨fun z => frame_residual l (congrFun z l), hS⟩, hl, ht,
    ht ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range y), hb, hD⟩
  have on : power_series_evaluation_condition (gen G) (algebraMap K R) y := ((o.gen N K J G).1 R _ y).1.2 ⟨p.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1, fun j =>
    (hS _ d (h j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩⟩
  obtain ⟨symmetric_shear_conjugation, -, cc⟩ := o.witt_coordinate_lift_with_extra_var N n a b e d K K R J (algebraMap K R) G γ l S y D h hγ' on hl
    (fun i c => (D i).map_algebraMap c) hD
  have fr := (o.polynomial_valuation_condition_63 N n d K R J G l S y D h p a b e γ hγ').1 1
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  refine AdjointGenerators.exists_quartic_duplication_matrix D opposite_eigenvalues_mul_eq_one l (fun z => x0 l (congrFun z l)) frame_residual hr symmetric_shear_conjugation (b := b) a0 p.frame (fun i j => AdjointGenerators.derivation_frame_base_change D fun O o => ?_)
    fun O o l' m S' => ?_
  · have := fr (X i ^ b * X j) O (by simpa using ((isHomogeneous_X K i).pow b).mul (isHomogeneous_X K j)) o
    rwa [mul_one, pow_one, map_mul, map_pow, aeval_X, aeval_X] at this
  · obtain ⟨φ, w, -, -, k⟩ := uniform_points_of_dehomogenization_2 (V := O) (algebraMap K R) o (z := (y l')⁻¹ • y) fun j =>
      (congrArg (· ∈ O) (inv_mul_eq_div (y l') (y j))).mpr (m j)
    have := cc l' S' (frame_residual l')
    rw [← k, mul_comm (eval₂ _ y _), ← div_eq_iff symmetric_shear_conjugation, mul_div_assoc] at this
    rw [← map_pow, ← this, map_mul, pow_succ]
    exact mul_le_of_le_one_left' (O.valuation_le_one _)

end ProjectiveVarieties_1.G
