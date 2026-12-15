import P.BoundedLatticePairsOfMem_M20449
import P.DifferentiableAtDetOfEntries_M23546

noncomputable section

open Filter Topology

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem continuous_polynomial_of_differential : DifferentialHypotheses → polynomial_continuity_condition_5 := by
  intro C n a Z
  obtain ⟨d1, -, d3, analytic_complexity_bound, -⟩ := C.D1 n Z
  have symmetric_shear_conjugation := (C.period_function_space n).1
  have ne : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, (exists_section_derivative_matrix (toP c y)).det ≠ 0 := fun c h y m z => by
    have := (d3 c (d1 c h).1 y m).2.2
    rw [(symmetric_shear_conjugation _ ((d1 c h).2 y m).1).1, z] at this
    simp at this
  have homogeneous_relations_change_basis : ∀ c c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → differentiable_chart_transitions c' → ∀ x ∈ c.source, x ∈ c'.source →
      (exists_section_derivative_matrix (toP c (c x))).det = (exists_section_derivative_matrix (toP c' (c' x))).det * (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c' (c x))).det := fun c c' h h' x m m' => by
    rw [(analytic_complexity_bound c c' (d1 c h).1 (d1 c' h').1 x ⟨m, m'⟩).2.2.1, (symmetric_shear_conjugation _ ((d1 c' h').2 _ (c'.map_source m')).1).2.2.1, Matrix.det_mul]
  have op : ∀ c c' : AnalyticLocalSection n Z.M, IsOpen (c.target ∩ c.symm ⁻¹' c'.source) := fun c c' => c.isOpen_inter_preimage_symm c'.open_source
  have nb : ∀ c c' : AnalyticLocalSection n Z.M, ∀ x ∈ c.source, x ∈ c'.source → c.target ∩ c.symm ⁻¹' c'.source ∈ 𝓝 (c x) := fun c c' x m m' =>
    (op c c').mem_nhds ⟨c.map_source m, by rw [Set.mem_preimage, c.left_inv m]; exact m'⟩
  have integral_of_derivation_valuation_bounds : ∀ c c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → differentiable_chart_transitions c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source, DifferentiableAt ℂ (c' ∘ c.symm) y :=
    fun c c' h h' y m => by
      have := ((analytic_complexity_bound c c' (d1 c h).1 (d1 c' h').1 (c.symm y) ⟨c.map_target m.1, m.2⟩).2.2.2.2.2 h h').1
      rwa [c.right_inv m.1] at this
  have hd : ∀ c c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → differentiable_chart_transitions c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source,
      DifferentiableAt ℂ (fun y => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c' y)).det) y := fun c c' h h' y m =>
    eventually_zero_of_wronskian_eq_zero.dif_105 fun i j => differentiableAt_pi.1 (eventually_zero_of_wronskian_eq_zero.has_deriv_at_radial_eval ((C.exists_preimage_of_mem_degree_zero _ _ _ _ (op c c') fun z q =>
      (integral_of_derivation_valuation_bounds c c' h h' z q).differentiableWithinAt).contDiffAt ((op c c').mem_nhds m)) (Pi.single j 1)) i
  have hp : ∀ Γ, chart_polynomial_condition_1 a Z Γ → ∀ (c : AnalyticLocalSection n Z.M) x, differentiable_chart_transitions c → x ∈ c.source →
      ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (local_section_value_2 a Γ c) y := fun Γ p c x h m => by
    obtain ⟨-, c', h', m', q⟩ := p.2 x
    have q' : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (local_section_value_2 a Γ c') ((c' ∘ c.symm) y) :=
      (integral_of_derivation_valuation_bounds c c' h h' _ (mem_of_mem_nhds (nb c c' x m m'))).continuousAt.eventually (by rw [Function.comp_apply, c.left_inv m]; exact q)
    filter_upwards [nb c c' x m m', q'] with y u v
    refine (((hd c c' h h' y u).pow a).mul (v.comp y (integral_of_derivation_valuation_bounds c c' h h' y u))).congr_of_eventuallyEq ?_
    filter_upwards [(op c c').mem_nhds u] with z w
    have := homogeneous_relations_change_basis c c' h h' _ (c.map_target w.1) w.2
    rw [c.right_inv w.1] at this
    change local_section_value_2 a Γ c z = (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c' z)).det ^ a * local_section_value_2 a Γ c' (c' (c.symm z))
    simp only [local_section_value_2]
    rw [this, c'.left_inv w.2]
    ring
  intro Γ p
  have nz : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, local_section_value_2 a Γ c y ≠ 0 := fun c h y m =>
    mul_ne_zero (pow_ne_zero a (ne c h y m)) (p.2 _).1
  refine ⟨fun c x h m => ⟨hp Γ p c x h m, nz c h _ (c.map_source m), fun c' h' m' => ⟨homogeneous_relations_change_basis c c' h h' x m m',
    eventually_of_mem (nb c c' x m m') (hd c c' h h')⟩, fun ζ e => eventually_zero_of_wronskian_eq_zero.coordinate_derivative_of_simple_root (hp Γ p c x h m) (nz c h _ (c.map_source m)) p.1 e⟩,
    fun Γ' p' => eventually_zero_of_wronskian_eq_zero.derivation_height_gap_bound (E := E n) fun x => ?_⟩
  have m := mem_chart_source (E n) x
  have h := Z.integral_of_derivation_valuation_bounds x
  generalize chartAt (E n) x = c at m h
  filter_upwards [hp Γ' p' c x h m, hp Γ p c x h m, c.open_target.mem_nhds (c.map_source m)] with y u v w
  refine (u.mul (v.inv (nz c h y w))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds w] with z k
  exact (mul_div_mul_left _ _ (pow_ne_zero a (ne c h z k))).symm.trans (div_eq_mul_inv _ _)

end ProjectiveVarieties_1.centralizes_rational_vector
