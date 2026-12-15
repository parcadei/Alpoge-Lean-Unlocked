module
public import P.LoPosAndLe_M79261
import P.LiftedFiltrationMono_M08120

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeReduction_4
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n j j' : ℕ}
inductive GeneralPosition_1 (D : CommonMeasureFamily W) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | exists_glued_residue_data {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) {j : ℕ}
      (hj : j ≤ n) : GeneralPosition_1 D E ((L.G j).up n E) (low D n (window_indicator η l) j E)
  | top : GeneralPosition_1 D E (witt_lift_matrix_condition W E) (witt_lift_matrix_condition W E)
structure Inv_100 (D : CommonMeasureFamily W) (γ : ℝ → ℝ≥0) (X : ∀ j, ReductionCompatible W j) : Prop where
  frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : characteristic_locus → ZMod (p ^ n)⦄, siegel_uniformization_1 E →
    Span (GeneralPosition_1 D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, siegel_uniformization_1 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : CommonMeasureFamily W} [W.IsDense] {E : characteristic_locus → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0}
  {X X' : ∀ j, ReductionCompatible W j}
omit [W.IsDense] in
theorem up_self (x : ReductionCompatible W j) : x.up j = x :=
  funext fun E => congrArg x (funext fun ω => residue_comp_self (E ω))
theorem low_pairing_eq_mul_prime_profile (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) (h : measurable_bounded_on_fundamental_interval p γ) (hj : j ≤ n) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W E) (low D n γ j E) = j * prime_profile_value p γ := by
  have top : witt_lift_matrix_condition W E = low D n (fun _ => 1) n E := by
    rw [← residue_profile_one (D := D) hE, low]
    exact PrimeResidueMeasures.residue_profile_congr (fun i hi => by unfold level_weight; split_ifs; rfl) E
  rw [top, window_pairing_eq_sum_integrals hp hE (measurable_bounded_on_fundamental_interval.const 1) h le_rfl, min_eq_right hj]
  simp [pri_101, prime_profile_value]
private theorem low_zero_profile (hE : siegel_uniformization_1 E) : low D n 0 j E = 0 := by
  rw [low, show level_weight (0 : ℝ → ℝ≥0) j = 0 from funext fun i => by simp [level_weight]]
  exact PrimeResidueMeasures.residue_profile_zero hE
private theorem polynomial_subspace_smul_pow (hE : siegel_uniformization_1 E) (h : measurable_bounded_on_fundamental_interval p γ) (c : ℝ≥0) :
    low D n (c • γ) j E = c • low D n γ j E := by
  unfold low
  rw [← PrimeResidueMeasures.residue_profile_smul hE (measurable_bounded_on_interval_transform h j)]
  exact congrArg (residue_profile_mem D n · E) (funext fun i => by by_cases hi : i < j <;> simp [level_weight, hi])
private theorem low_add (hE : siegel_uniformization_1 E) (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (residue_profile_add_smul (measurable_bounded_on_interval_transform h j) (measurable_bounded_on_interval_transform h' j) 1 hE).1]
  exact congrArg (residue_profile_mem D n · E) (funext fun i => by by_cases hi : i < j <;> simp [level_weight, hi])
variable (D) in
theorem projective_ideal_of_chart_generators (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) :
    ∃ h_arg_3910, CompatiblePairingCone (invariant_form_matrix W n E) h_arg_3910 (PrimeResidueMeasures.residue_lift_set D E) (GeneralPosition_1 D E) := by
  obtain ⟨h_arg_3910, adj_100, the_104⟩ := exists_complement_of_equivariant D hE
  have mass : ∀ {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) {j : ℕ}, j ≤ n →
      matrix_family_bilinear_form (low D n (window_indicator η l) j E) (witt_lift_matrix_condition W E) ≤ matrix_family_bilinear_form ((L.G j).up n E) (witt_lift_matrix_condition W E) := by
    intro η l h L j hj
    rw [matrix_family_pairing_comm, matrix_family_pairing_comm _ (witt_lift_matrix_condition W E), low_pairing_eq_mul_prime_profile hp hE (window_indicator_measurable_bounded_1 _ _) hj, prime_profile_value, h.window_indicator_moments.1,
      ((L.good _).lifted_filtration_properties h hj).2.2.2.2.1 E hE]
  refine ⟨h_arg_3910, adj_100, PrimeResidueMeasures.residue_lift_pairing_cone hE, the_104, fun x y hxy => ?_, fun x y hxy => ?_,
    fun x y x' y' hxy hxy' => ?_⟩
  · cases hxy
    exacts [lie_commutator_criterion (window_indicator_measurable_bounded_1 _ _) _, ⟨_, fun _ => measurable_bounded_on_fundamental_interval.const 1, (residue_profile_one hE).symm⟩]
  · cases hxy with | exists_glued_residue_data h _ L hj => exact invariant_form_corner_bounds h L hj hE | top => exact SquareCornerBounds.exists_root_reflection_matrix _ _
  · cases hxy with
    | exists_glued_residue_data h hI L hj =>
      cases hxy' with
      | exists_glued_residue_data h' hI' L' hj' => rw [window_pairing_eq_sum_integrals hp hE (window_indicator_measurable_bounded_1 _ _) (window_indicator_measurable_bounded_1 _ _) hj,
          breakpoint_pairing_bound h h' hI hI' L L' hj hj' hE]
      | top => exact mass h L hj
    | top =>
      cases hxy' with
      | exists_glued_residue_data h' hI' L' hj' => rw [matrix_family_pairing_comm, matrix_family_pairing_comm (witt_lift_matrix_condition W E)]; exact mass h' L' hj'
      | top => exact le_rfl

namespace Inv_100
variable (hp : 7 ≤ p) (F : Inv_100 D γ X)
include hp F
theorem mab_100 (hj : j ≤ n) (hE : siegel_uniformization_1 E) : SquareCornerBounds (invariant_form_matrix W n E) ((X j).up n E) (low D n γ j E) :=
  (projective_ideal_of_chart_generators D hp hE).choose_spec.corner_bounds_of_span (F.span hj hE)
theorem independent_sum_matrix_estimate (F' : Inv_100 D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((X j).up n E) ((X' j').up n E) = matrix_family_bilinear_form (low D n γ j E) (low D n γ' j' E) :=
  (projective_ideal_of_chart_generators D hp hE).choose_spec.pairing_eq_of_span (F.span hj hE) (F'.span hj' hE)
theorem paired_integrals_eq_diagonal (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W E) ((X j).up n E) = matrix_family_bilinear_form (witt_lift_matrix_condition W E) (low D n γ j E) :=
  (projective_ideal_of_chart_generators D hp hE).choose_spec.pairing_eq_of_span (.gen .top) (F.span hj hE)
theorem galois_family_estimate (F' : Inv_100 D γ' X') (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, F.independent_sum_matrix_estimate hp F hj hj hE,
    F'.independent_sum_matrix_estimate hp F' hj hj hE, F.independent_sum_matrix_estimate hp F' hj hj hE]
end Inv_100
theorem mem_polar_of_residue_tests (hp : 7 ≤ p) (hE : siegel_uniformization_1 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bounded_on_fundamental_interval p (δ i))
    {x : W.M.F} (h : SquareCornerBounds (invariant_form_matrix W n E) x (residue_profile_mem D n δ E)) : mem_polar_cone_1 x := by
  simpa using (SquareCornerBounds.admissible_ray_of_local_bounds hE (by omega) hδ h).1 0
theorem Inv_100.equivariant_filtration_assignment_of_approx (hp : 7 ≤ p) (F : Inv_100 D γ X) (hj : j ≤ n) : EquivariantFiltrationAssignment ((X j).up n) := by
  refine weighted_witt_coordinate_set_inclusion.equivariant_filtration_assignment_up hj ⟨F.eqv j, fun E hE => ?_⟩
  have := F.mab_100 hp le_rfl hE
  rw [up_self] at this
  exact mem_polar_of_residue_tests hp hE (measurable_bounded_on_interval_transform F.frame_vanishing_and_independence j) this

theorem invariant_family_of_elimination {η l : ℝ} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) (L : FiltrationBreakpoints D η l) :
    Inv_100 D (window_indicator η l) L.G where
  frame_vanishing_and_independence := window_indicator_measurable_bounded_1 η l
  span _ _ hj _ _ := .gen (.exists_glued_residue_data h hI L hj)
  eqv j := (L.good j).equivariant_filtration_assignment_of_approx.eqv
  unit j := (L.good j).unit
  sh _ _ _ i hj hj' hi := lifted_monomial_relation h L i hj hj' hi
theorem integral_polynomial_data_of_expansion : Inv_100 D 0 fun _ _ => 0 where
  frame_vanishing_and_independence := PrimeResidueMeasures.measurable_bounded_zero
  span _ _ _ _ hE := by rw [low_zero_profile hE]; exact .zero
  eqv _ g _ _ := pri_109 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem Inv_100.smul (F : Inv_100 D γ X) (c : ℝ≥0) : Inv_100 D (c • γ) fun j E => c • X j E where
  frame_vanishing_and_independence := F.frame_vanishing_and_independence.smul c
  span _ _ hj _ hE := by rw [polynomial_subspace_smul_pow hE F.frame_vanishing_and_independence]; exact (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem homogeneous_circuit_comparison {κ : ZMod (p ^ n)} {x x' y y' : ReductionCompatible W n} (hx : EquivariantFiltrationAssignment x) (hx' : EquivariantFiltrationAssignment x')
    (hxx : ∀ E, siegel_uniformization_1 E → mem_polar_cone_1 (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x y) (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit κ x' y') :
    PrimeResidueMeasures.HomogeneousMonomialCircuit κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have swap : ∀ {L : characteristic_locus → ZMod (p ^ n)}, siegel_uniformization_1 (exi_114 L E') →
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 hL
    exact ((polar_cone_of_indep ind (hx.preserved_under_nonneg_shift _ u) (hx'.preserved_under_nonneg_shift _ u) (hxx _ u) (hx.eqv.exists_base_coordinates_of_galois_stable_line u) (hx'.eqv.exists_base_coordinates_of_galois_stable_line u)
      (hy.exists_base_coordinates_of_galois_stable_line u') (hy'.exists_base_coordinates_of_galois_stable_line u')).2.2).symm
  rw [swap (PrimeResidueMeasures.uniformization_shear_1 hE κ), s E E' hE, s' E E' hE, swap hE]
theorem Inv_100.box (hp : 7 ≤ p) (F : Inv_100 D γ X) (F' : Inv_100 D γ' X') :
    Inv_100 D (γ + γ') fun j E => X j E ⊞₂ X' j E where
  frame_vanishing_and_independence := F.frame_vanishing_and_independence.add F'.frame_vanishing_and_independence
  span _ _ hj _ hE := by rw [low_add hE F.frame_vanishing_and_independence F'.frame_vanishing_and_independence]; exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [smul_box_add, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := homogeneous_circuit_comparison (F.equivariant_filtration_assignment_of_approx hp hj) (F'.equivariant_filtration_assignment_of_approx hp hj) (fun E hE => by
      have mab_100 := (projective_ideal_of_chart_generators D hp hE).choose_spec.corner_bounds_of_span ((F.span hj hE).box (F'.span hj hE))
      rw [← low_add hE F.frame_vanishing_and_independence F'.frame_vanishing_and_independence] at mab_100
      exact mem_polar_of_residue_tests hp hE (measurable_bounded_on_interval_transform (F.frame_vanishing_and_independence.add F'.frame_vanishing_and_independence) j) mab_100)
    (F.equivariant_filtration_assignment_of_approx hp hj').eqv (F'.equivariant_filtration_assignment_of_approx hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
variable (D) in
theorem exists_large_invariant_siegel_fiber (hp : 7 ≤ p) (h : InseparableResidueComparison p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' X, Inv_100 D γ' X ∧ summable_on_cone_of_polynomial_bound p γ γ' < ε := by
  obtain ⟨k, η, l, c, hw, hd⟩ := exists_window_approximation hp h hε
  have L i := (exists_additive_lp_isometry (D := D) (hw i).1).some
  have sum : ∀ s : Finset (Fin k), ∃ X, Inv_100 D (∑ i ∈ s, c i • window_indicator (η i) (l i)) X := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, integral_polynomial_data_of_expansion⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨_, ((invariant_family_of_elimination (hw a).1 (hw a).2 (L a)).smul (c a)).box hp ih.choose_spec⟩
  exact ⟨_, _, (sum Finset.univ).choose_spec, hd⟩
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeReduction_4
