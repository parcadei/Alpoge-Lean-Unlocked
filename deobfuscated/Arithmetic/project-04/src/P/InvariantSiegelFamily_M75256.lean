module
public import P.LoPosAndLe_M65020
import P.LiftedFiltrationMono_M80197

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeReduction_4
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n j j' : ℕ}

inductive GeneralPosition_1 (D : CommonMeasureFamily W) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | exists_glued_residue_data {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {j : ℕ} (hj : j ≤ n) :
      GeneralPosition_1 D E ((L.G j).up n E) (low D n (window_indicator η l) j E)
  | top : GeneralPosition_1 D E (witt_lift_matrix_condition W E) (witt_lift_matrix_condition W E)

structure Inv_100 (D : CommonMeasureFamily W) (γ : ℝ → ℝ≥0) (X : ∀ j, ReductionCompatible W j) : Prop where
  frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : characteristic_locus → ZMod (p ^ n)⦄, siegel_uniformization_1 E → Span (GeneralPosition_1 D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, siegel_uniformization_1 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : CommonMeasureFamily W} [W.IsDense] {E : characteristic_locus → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, ReductionCompatible W j}

omit [W.IsDense] in
theorem up_self (x : ReductionCompatible W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => residue_comp_self _)

theorem low_pairing_eq_mul_prime_profile (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) (h : measurable_bounded_on_fundamental_interval p γ) (hj : j ≤ n) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W E) (low D n γ j E) = j * prime_profile_value p γ := by
  have one : witt_lift_matrix_condition W E = low D n 1 n E := by
    rw [← residue_profile_one (D := D) hE]
    exact PrimeResidueMeasures.residue_profile_congr (fun i hi => by simp [level_weight, hi]) E
  rw [one, window_pairing_eq_sum_integrals hp hE PrimeResidueMeasures.measurable_bounded_one h le_rfl, min_eq_right hj]
  simp [pri_101, prime_profile_value]

variable (D) in
theorem projective_ideal_of_chart_generators (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) : ∃ h_arg_3910, CompatiblePairingCone (invariant_form_matrix W n E) h_arg_3910 (PrimeResidueMeasures.residue_lift_set D E) (GeneralPosition_1 D E) := by
  obtain ⟨h_arg_3910, adj_100, the_104⟩ := exists_complement_of_equivariant D hE
  have mass : ∀ {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) {j : ℕ} (hj : j ≤ n),
      matrix_family_bilinear_form (witt_lift_matrix_condition W E) (low D n (window_indicator η l) j E) = matrix_family_bilinear_form (witt_lift_matrix_condition W E) ((L.G j).up n E) := fun h L j hj => by
    rw [low_pairing_eq_mul_prime_profile hp hE (window_indicator_measurable_bounded_1 _ _) hj, ((L.good j).lifted_filtration_properties h hj).2.2.2.2.1 E hE, prime_profile_value, h.window_indicator_moments.1]
  refine ⟨h_arg_3910, adj_100, PrimeResidueMeasures.residue_lift_pairing_cone hE, the_104, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | exists_glued_residue_data h hI L hj => exact lie_commutator_criterion (window_indicator_measurable_bounded_1 _ _) _
    | top => exact ⟨_, fun _ => PrimeResidueMeasures.measurable_bounded_one, (residue_profile_one hE).symm⟩
  · cases hx with
    | exists_glued_residue_data h hI L hj => exact invariant_form_corner_bounds h L hj hE
    | top => exact SquareCornerBounds.exists_root_reflection_matrix _ _
  · cases hx with
    | exists_glued_residue_data h hI L hj =>
      cases hx' with
      | exists_glued_residue_data h' hI' L' hj' =>
        rw [breakpoint_pairing_bound h h' hI hI' L L' hj hj' hE, window_pairing_eq_sum_integrals hp hE (window_indicator_measurable_bounded_1 _ _) (window_indicator_measurable_bounded_1 _ _) hj]
      | top => rw [matrix_family_pairing_comm, mass h L hj, matrix_family_pairing_comm]
    | top =>
      cases hx' with
      | exists_glued_residue_data h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace Inv_100
variable (hp : 7 ≤ p) (F : Inv_100 D γ X)
include hp F
theorem mab_100 (hj : j ≤ n) (hE : siegel_uniformization_1 E) : SquareCornerBounds (invariant_form_matrix W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := projective_ideal_of_chart_generators D hp hE
  G.corner_bounds_of_span (F.span hj hE)
theorem independent_sum_matrix_estimate (F' : Inv_100 D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((X j).up n E) ((X' j').up n E) = matrix_family_bilinear_form (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := projective_ideal_of_chart_generators D hp hE
  G.pairing_eq_of_span (F.span hj hE) (F'.span hj' hE)
theorem paired_integrals_eq_diagonal (hj : j ≤ n) (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) ((X j).up n E) = matrix_family_bilinear_form (witt_lift_matrix_condition W E) (low D n γ j E) :=
  let ⟨_, G⟩ := projective_ideal_of_chart_generators D hp hE
  G.pairing_eq_of_span (.gen .top) (F.span hj hE)
theorem galois_family_estimate (F' : Inv_100 D γ' X') (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq,
    F.independent_sum_matrix_estimate hp F hj hj hE, F'.independent_sum_matrix_estimate hp F' hj hj hE, F.independent_sum_matrix_estimate hp F' hj hj hE]
end Inv_100

theorem mem_polar_of_residue_tests (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i)) {x : W.M.F}
    (h : SquareCornerBounds (invariant_form_matrix W n E) x (residue_profile_mem D n δ E)) : mem_polar_cone_1 x := by
  simpa using (SquareCornerBounds.admissible_ray_of_local_bounds hE (by omega) hδ h).1 0

theorem Inv_100.equivariant_filtration_assignment_of_approx (hp : 7 ≤ p) (F : Inv_100 D γ X) (hj : j ≤ n) : EquivariantFiltrationAssignment ((X j).up n) :=
  ⟨(F.eqv j).comp (residue_map_of_le hj), fun _ hE => mem_polar_of_residue_tests hp hE (measurable_bounded_on_interval_transform F.frame_vanishing_and_independence j) (F.mab_100 hp hj hE)⟩

theorem invariant_family_of_elimination {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) : Inv_100 D (window_indicator η l) L.G where
  frame_vanishing_and_independence := window_indicator_measurable_bounded_1 η l
  span _ _ hj _ _ := .gen (.exists_glued_residue_data h hI L hj)
  eqv j := (L.good j).equivariant_filtration_assignment_of_approx.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := lifted_monomial_relation h L i

theorem integral_polynomial_data_of_expansion : Inv_100 D 0 fun _ _ => 0 where
  frame_vanishing_and_independence := PrimeResidueMeasures.measurable_bounded_zero
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← PrimeResidueMeasures.residue_profile_zero (D := D) hE]
      exact PrimeResidueMeasures.residue_profile_congr (fun i _ => by simp [level_weight]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := pri_109 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem Inv_100.smul (F : Inv_100 D γ X) (c : ℝ≥0) : Inv_100 D (c • γ) fun j E => c • X j E where
  frame_vanishing_and_independence := F.frame_vanishing_and_independence.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← PrimeResidueMeasures.residue_profile_smul hE (measurable_bounded_on_interval_transform F.frame_vanishing_and_independence j)]
      exact PrimeResidueMeasures.residue_profile_congr (fun i _ => by simp [level_weight]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem homogeneous_circuit_comparison {κ : ZMod (p ^ n)} {x x' y y' : ReductionCompatible W n} (hx : EquivariantFiltrationAssignment x) (hx' : EquivariantFiltrationAssignment x')
    (hxx : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x' y') :
    PrimeResidueMeasures.HomogeneousMonomialCircuit κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have filtration_estimate_of_indep : ∀ {L}, siegel_uniformization_1 (exi_114 L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hL
    exact (polar_cone_of_indep ind (hx.preserved_under_nonneg_shift _ h₁) (hx'.preserved_under_nonneg_shift _ h₁) (hxx _ h₁) (hx.eqv.exists_base_coordinates_of_galois_stable_line h₁) (hx'.eqv.exists_base_coordinates_of_galois_stable_line h₁) (hy.exists_base_coordinates_of_galois_stable_line h₂)
      (hy'.exists_base_coordinates_of_galois_stable_line h₂)).2.2.symm
  beta_reduce
  rw [filtration_estimate_of_indep hE, filtration_estimate_of_indep (PrimeResidueMeasures.uniformization_shear_1 hE κ), s E E' hE, s' E E' hE]

theorem Inv_100.box (hp : 7 ≤ p) (F : Inv_100 D γ X) (F' : Inv_100 D γ' X') : Inv_100 D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : characteristic_locus → ZMod (p ^ n)⦄, siegel_uniformization_1 E →
      Span (GeneralPosition_1 D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (residue_profile_add_smul (measurable_bounded_on_interval_transform F.frame_vanishing_and_independence j) (measurable_bounded_on_interval_transform F'.frame_vanishing_and_independence j) 1 hE).1]
      exact PrimeResidueMeasures.residue_profile_congr (fun i _ => by by_cases hi : i < j <;> simp [level_weight, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    frame_vanishing_and_independence := F.frame_vanishing_and_independence.add F'.frame_vanishing_and_independence
    span := span
    eqv j g E hE := by rw [smul_box_add, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := homogeneous_circuit_comparison (F.equivariant_filtration_assignment_of_approx hp hj) (F'.equivariant_filtration_assignment_of_approx hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := projective_ideal_of_chart_generators D hp hE
        mem_polar_of_residue_tests hp hE (measurable_bounded_on_interval_transform (F.frame_vanishing_and_independence.add F'.frame_vanishing_and_independence) j) (G.corner_bounds_of_span (span hj hE)))
      (F.equivariant_filtration_assignment_of_approx hp hj').eqv (F'.equivariant_filtration_assignment_of_approx hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem exists_large_invariant_siegel_fiber (hp : 7 ≤ p) (h : InseparableResidueComparison p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, Inv_100 D γ' X ∧ summable_on_cone_of_polynomial_bound p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := exists_window_approximation hp h hε
  obtain ⟨X, F⟩ : ∃ X, Inv_100 D (∑ i, c i • window_indicator (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, Inv_100 D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, integral_polynomial_data_of_expansion⟩ fun i _ => ?_
    obtain ⟨L⟩ := exists_additive_lp_isometry (D := D) (par i).1
    exact ⟨_, (invariant_family_of_elimination (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end Ari_102.Pri_101.PrimeReduction_4
