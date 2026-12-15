import P.ScaleDominates_M61470
import P.AlgebraicIndependentOfAdjoinEqTop_M06717
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.DedekindValuations_4.C
open Polynomial WithZero UniformBounds_1 UniformPoints_1.C Set

theorem valuation_bound_of_finset_bound (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) : UniformPoints_1.C.local_valuation_representation_spec := by
  classical
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E finite_of_separating_valuations g even_coordinate_form μ
  have rr := fun m => ((uniform_points_of_polynomial_bounds k K finite_of_separating_valuations.fg σ z D finite_of_separating_valuations).1 μ m).1
  have sp : ∀ (W : Valuation M ℤᵐ⁰) (γ : ℤᵐ⁰) c, (∀ s, W (algebraMap k M s) ≤ 1) → (∀ a ≤ c, ∀ h ∈ valuation_filtration_piece D μ a, W (algebraMap K M h * y ^ a) ≤ γ) →
      ∀ f ∈ power_span D μ y c, W f ≤ γ := fun W γ c o h f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, l, s, n, rfl⟩ := m; exact h a l s n
    | zero => simp
    | add f f' _ _ a b => exact W.map_add_le a b
    | smul s f _ a => rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (o s)).trans a
  obtain ⟨I, ist_101, ite_101, ite_102⟩ := log_quadratic_bound g finite_of_separating_valuations even_coordinate_form
  have h_loc_19286 : I y = exp 1 := by simpa using ite_102 1 one_ne_zero 1
  have q := I.isEquiv_valuation_valuationSubring
  have is_integrally_closed_mv_polynomial_fin : ∀ f (c : ℕ), I.valuationSubring.valuation f ≤ I.valuationSubring.valuation y ^ c ↔ I f ≤ exp (c : ℤ) := fun f c => by
    rw [← map_pow, ← q, map_pow, h_loc_19286, ← exp_nsmul, nsmul_one]
  have fou_104 : I y⁻¹ = exp (-1) := by rw [map_inv₀, h_loc_19286, exp_neg]
  refine ⟨{O | valuation_scale_dominates E (y ^ 2)⁻¹ O ∧ ∀ c, ∀ f ∈ power_span D μ y c, f ∈ O}, I.valuationSubring, forall_mem_insert.2 ⟨ist_101, fun O h => h.1⟩,
    ⟨inv_ne_zero (frame_residual finite_of_separating_valuations even_coordinate_form), q.lt_one_iff_lt_one.1 (by rw [fou_104, ← exp_zero, exp_lt_exp]; omega), fun a l => (q _ _).1 ((valuation_eval_var_lt_one (q.lt_one_iff_lt_one.2 l)).trans fou_104.ge)⟩,
    fun c f => ⟨fun m => ⟨fun O h => h.2 c f m, (is_integrally_closed_mv_polynomial_fin f c).2 (sp I _ c ist_101.1.2 (fun a l s _ => ?_) f m)⟩, fun ⟨h, l⟩ => ?_⟩⟩
  · by_cases n : s = 0
    · simp [n]
    · rw [ite_102 s n, exp_le_exp]
      exact_mod_cast l
  obtain ⟨p, rfl⟩ := fin g finite_of_separating_valuations even_coordinate_form (f := f) fun O a b => h O ⟨a, fun c f m => by
    induction m using Submodule.span_induction with
    | mem f m => obtain ⟨a, -, s, -, rfl⟩ := m; exact aeval_monomial (R := K) y ▸ b (monomial a s)
    | zero => exact zero_mem O
    | add f f' _ _ a b => exact add_mem a b
    | smul s f _ e => rw [Algebra.smul_def]; exact mul_mem (a.1.2 s) e⟩
  have exists_monic_division_degree_bound : ∀ P (u : σ → K) i, is_valuation_minimal k P u i → siegel_uniformization_1 P (u i) → ∀ a π, siegel_uniformization_1 P π → EtaleSolution D P a (p.coeff a * π ^ (a - a ⌈/⌉ μ P)) 1 := fun P u i d n a π r => by
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := con_100 g finite_of_separating_valuations even_coordinate_form exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd d n (μ P)
    have bounded_complexity_of_uniform_implication := (dvd_of_frequently_pow_dvd k K finite_of_separating_valuations.fg σ P u i d).1
    have t : ∀ s a π, siegel_uniformization_1 P π → (EtaleSolution D P a (s * π ^ (a - a ⌈/⌉ μ P)) 1 ↔ W (algebraMap K M s * y ^ a) ≤ 1) := fun s a π r => by
      rw [(finite_bound_of_analytic_condition k K finite_of_separating_valuations.fg σ z D finite_of_separating_valuations P bounded_complexity_of_uniform_implication).2.1 u i _ _ _ d n, one_mul, ← map_pow, analytic_tensor_entry s a π r]
    exact (t _ a π r).2 ((twm_100 p a).trans (h _ ⟨tez_100, fun c => sp W 1 c tez_100.1.2 fun a _ s m => (t s a _ n).1 ((rr a s).1 m P bounded_complexity_of_uniform_implication _ n)⟩))
  rw [aeval_option_map_of_fixed]
  refine sum_mem fun a m => Submodule.subset_span ⟨a, ?_, _, (rr a _).2 fun P d π r => ?_, rfl⟩
  · have := (ite_101 p a).trans ((is_integrally_closed_mv_polynomial_fin _ c).1 l)
    rw [ite_102 _ (mem_support_iff.1 m), exp_le_exp] at this
    exact_mod_cast this
  rcases dvd_of_locally_bounded_ratio k K finite_of_separating_valuations.fg σ z D finite_of_separating_valuations P d with e | ⟨u, i, e, n⟩
  swap
  · exact exists_monic_division_degree_bound P u i e n a π r
  cases a with
  | succ a => simpa [add_comm] using (e (p.coeff (a + 1) * π ^ (a + 1 - (a + 1) ⌈/⌉ μ P))).mul ((e 1).pow a)
  | zero =>
    rw [vanishing_of_opposite_linear_forms, Nat.zero_sub, pow_zero, mul_one, P.valuation_le_one_iff]
    have ex : ∀ j, ∃ w ∈ P, w = z j ∨ w⁻¹ = z j := fun j => (P.mem_or_inv_mem (z j)).elim (fun a => ⟨_, a, .inl rfl⟩) fun a => ⟨_, a, .inr (inv_inv _)⟩
    choose w tez_100 twm_100 using ex
    have le : IntermediateField.adjoin k (range z) ≤ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j => by
      have : w j ∈ IntermediateField.adjoin k (Finset.univ.image w : Set K) := IntermediateField.subset_adjoin k _ (by simp)
      exact (twm_100 j).elim (· ▸ this) (· ▸ inv_mem this))
    have := finite_of_separating_valuations.fin
    refine height_pair_one k K finite_of_separating_valuations.fg σ z D finite_of_separating_valuations (Finset.univ.image w) ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k (range z)) x).ringHom_of_comp_eq
      (IntermediateField.inclusion le).toRingHom (RingHom.id K) (IntermediateField.inclusion le).injective rfl⟩ _ (fun O ⟨_, u, i, t, _⟩ => ?_) P d.2 (by simpa using tez_100)
    obtain ⟨-, -, ⟨ϖ, s⟩, b, -⟩ := dvd_of_frequently_pow_dvd k K finite_of_separating_valuations.fg σ O u i t
    have := exists_monic_division_degree_bound O _ i (b ϖ s) (by rwa [Function.update_self]) 0 ϖ s
    rwa [vanishing_of_opposite_linear_forms, Nat.zero_sub, pow_zero, mul_one, O.valuation_le_one_iff] at this
end UniformPoints_1.DedekindValuations_4.C
