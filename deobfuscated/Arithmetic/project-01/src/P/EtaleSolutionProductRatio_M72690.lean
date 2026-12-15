import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154

set_option autoImplicit false
namespace UniformPoints_1.ValuationBasis
open UniformBounds_1 ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {δ : Derivation k K K}
theorem valuation_eval_degree_bound (valuation_specialization_of_integral_generator : ∀ a ∈ O, δ a ∈ O) {η Y : K} (e : η ∈ O) (y : Y ∈ O) (n : η ≠ 0) : η ^ 2 * δ (Y / η) ∈ O := by
  have : η ^ 2 * δ (Y / η) = η * δ Y - Y * δ η := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  exact this ▸ sub_mem (mul_mem e (valuation_specialization_of_integral_generator _ y)) (mul_mem y (valuation_specialization_of_integral_generator _ e))
variable (O δ) in
def RationalMatrixFamilyBounds (r t : K) : Prop := t ≠ 0 ∧ r * δ t / t ∈ O
theorem RationalMatrixFamilyBounds.mul {r a b : K} (p : RationalMatrixFamilyBounds O δ r a) (q : RationalMatrixFamilyBounds O δ r b) : RationalMatrixFamilyBounds O δ r (a * b) := ⟨mul_ne_zero p.1 q.1, by
  have : r * δ (a * b) / (a * b) = r * δ a / a + r * δ b / b := by
    have := p.1
    have := q.1
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  exact this ▸ add_mem p.2 q.2⟩
theorem RationalMatrixFamilyBounds.exi_104 {r a : K} (p : RationalMatrixFamilyBounds O δ r a) : RationalMatrixFamilyBounds O δ r a⁻¹ := ⟨inv_ne_zero p.1, by
  have : r * δ a⁻¹ / a⁻¹ = -(r * δ a / a) := by
    have := p.1
    rw [Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
  exact this ▸ neg_mem p.2⟩
theorem RationalMatrixFamilyBounds.pow {r a : K} (p : RationalMatrixFamilyBounds O δ r a) (n : ℕ) : RationalMatrixFamilyBounds O δ r (a ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp [O.zero_mem]⟩
  | succ n ih => exact pow_succ a n ▸ ih.mul p
theorem eta_100 (valuation_specialization_of_integral_generator : ∀ a ∈ O, δ a ∈ O) {η ρ S : K} (e : η ∈ O) (r : ρ ∈ O) (s : S ∈ O) (e0 : η ≠ 0) (tendsto_inv_pow_at_top_zero : ρ ≠ 0) (p c m : ℕ) :
    η ^ 2 * (ρ / (η ^ p * (η ^ c * ρ ^ m)⁻¹)) * δ (S * (η ^ p * (η ^ c * ρ ^ m)⁻¹)) ∈ O := by
  have a : RationalMatrixFamilyBounds O δ (η * ρ) η := ⟨e0, by
    rw [mul_assoc, mul_div_cancel_left₀ _ e0]
    exact mul_mem r (valuation_specialization_of_integral_generator _ e)⟩
  have b : RationalMatrixFamilyBounds O δ (η * ρ) ρ := ⟨tendsto_inv_pow_at_top_zero, by
    rw [mul_right_comm, mul_div_cancel_right₀ _ tendsto_inv_pow_at_top_zero]
    exact mul_mem e (valuation_specialization_of_integral_generator _ r)⟩
  obtain ⟨t0, t⟩ := (a.pow p).mul ((a.pow c).mul (b.pow m)).exi_104
  generalize η ^ p * (η ^ c * ρ ^ m)⁻¹ = T at t0 t ⊢
  have : η ^ 2 * (ρ / T) * δ (S * T) = η * (S * (η * ρ * δ T / T) + η * ρ * δ S) := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  exact this ▸ mul_mem e (add_mem (mul_mem s t) (mul_mem (mul_mem e r) (valuation_specialization_of_integral_generator _ s)))
theorem analytic_ne_zero_neighborhood {π : K} (u : siegel_uniformization_1 O π) (N : ℕ) : ∀ f : K, O.valuation π ^ N ≤ O.valuation f → O.valuation f ≤ 1 → ∃ (a : ℕ) (ε : K), O.valuation ε = 1 ∧ f = π ^ a * ε := by
  induction N with
  | zero => exact fun f p q => ⟨0, f, q.antisymm (by simpa using p), by simp⟩
  | succ N ih =>
    intro f p q
    rcases q.eq_or_lt with q | q
    · exact ⟨0, f, q, by simp⟩
    have v : 0 < O.valuation π := (Valuation.pos_iff _).2 u.1
    obtain ⟨a, ε, e, h⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ v, ← pow_succ]; exact p) (by rw [map_div₀, div_le_one₀ v]; exact u.2.2 f q)
    exact ⟨a + 1, ε, e, by rw [pow_succ, mul_right_comm, ← h, div_mul_cancel₀ _ u.1]⟩
theorem drop [CharZero k] (o : Over k O) (valuation_specialization_of_integral_generator : ∀ a ∈ O, δ a ∈ O) {π f : K} (u : siegel_uniformization_1 O π) (d : δ π = 1) {N : ℕ} (p : O.valuation π ^ (N + 1) ≤ O.valuation f) (q : O.valuation f < 1) :
    O.valuation π ^ N ≤ O.valuation (δ f) := by
  obtain ⟨a, ε, e, rfl⟩ := analytic_ne_zero_neighborhood u _ f p q.le
  rcases a with _ | a
  · simp [e] at q
  have n : O.valuation ((a + 1 : ℕ) : K) = 1 := by
    have z : ((a + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 a.succ_ne_zero
    have h1 := (O.valuation_le_one_iff _).2 (o ((a + 1 : ℕ) : k))
    have h2 := (O.valuation_le_one_iff _).2 (o ((a + 1 : ℕ) : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 z))] at h2
    rw [← map_natCast (algebraMap k K)]
    exact h1.antisymm h2
  have c : δ (π ^ (a + 1) * ε) = π ^ a * ((a + 1 : ℕ) * ε + π * δ ε) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, d]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have w : O.valuation (((a + 1 : ℕ) : K) * ε) = 1 := by rw [map_mul, n, e, one_mul]
  rw [c, map_mul, Valuation.map_add_eq_of_lt_left _ (by
    rw [w, map_mul]
    exact mul_lt_one_of_lt_of_le u.2.1 ((O.valuation_le_one_iff _).2 (valuation_specialization_of_integral_generator _ ((O.valuation_le_one_iff _).1 e.le)))), w, mul_one, map_pow]
  rw [map_mul, e, mul_one, map_pow, pow_succ, pow_succ] at p
  exact le_of_mul_le_mul_right p ((Valuation.pos_iff _).2 u.1)
variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem homogeneous_gradient_estimate (h c : σ → K) (m : ∀ a b, c b * D a (h b) ∈ O) : (∏ b, c b) * eval_complexity_bound D h ∈ O := by
  rw [eval_complexity_bound, ← Matrix.det_mul_row, Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => m _ _)
theorem valuation_of_transcendence_basis {u : σ → K} (du : ∀ a b, D a (u b) = if a = b then 1 else 0) (i : σ) (f : K) : eval_complexity_bound D (Function.update u i f) = D i f := by
  have : (Matrix.of fun a b => D a (Function.update u i f b)) = (1 : Matrix σ σ K).updateCol i fun a => D a f := by
    ext a b
    by_cases h : b = i
    · subst h
      simp
    · simp [h, du, Matrix.one_apply]
  rw [eval_complexity_bound, this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl
theorem exists_map_of_projective_relations [CharZero k] (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) {z u : σ → K} {i : σ} (f : OrthogonalTripotentDecomposition z D) (d : is_valuation_minimal k O u i) (p : siegel_uniformization_1 O (u i)) :
    eval_complexity_bound D u ≠ 0 ∧ ∃ D', OrthogonalTripotentDecomposition (k := k) u D' ∧ (∀ h, eval_complexity_bound D h = eval_complexity_bound D u * eval_complexity_bound D' h) ∧ ∀ a, ∀ y ∈ O, D' a y ∈ O := by
  obtain ⟨⟨D', f', -⟩, h⟩ := exists_homogeneous_of_bounded_polynomial k K f.fg σ u d.1
  refine ⟨(h z D f).1, D', f', (h z D f).2 D' f', fun a y m => aev_100 k K f.fg σ O u i ((D' a).restrictScalars ℤ) d p ?_ y trivial m⟩
  rintro _ (⟨c, rfl⟩ | ⟨b, rfl⟩) -
  · exact (show D' a (algebraMap k K c) = 0 from (D' a).map_algebraMap c).symm ▸ O.zero_mem
  · refine (show D' a (u b) = _ from f'.dual a b).symm ▸ ?_
    split_ifs
    exacts [O.one_mem, O.zero_mem]
theorem matrix_specialization_of_nonzero_coord [CharZero k] (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (finite_bound_of_analytic_condition : etale_solution_closure_laws) {ι : Type} [Fintype ι] {z y u : σ → K} (f : OrthogonalTripotentDecomposition z D) {x : ι → K} {b : ι} (exi_122 : x b ≠ 0) {i : σ}
    (hy : ∀ j, y j ∈ range fun l => x l / x b) (hu : ∀ j ≠ i, u j ∈ range fun l => x l / x b) (wei_121 : eval_complexity_bound D y ≠ 0) {m c : ℕ} {g : K} (g_of_lefschetz_and_symmetric_operators : PairedRepresentationBounds D m (fun O => ht x O ^ c) g) :
    PairedRepresentationBounds D (m + 2) (fun O => ht x O ^ (c + 4 * Fintype.card σ)) (g * (x b ^ (2 * Fintype.card σ) * eval_complexity_bound D y) ^ 2) ∧ PairedRepresentationBounds D (m + 2) (fun O => ht x O ^ (c + 4 * Fintype.card σ))
      (x b ^ (c + 4 * Fintype.card σ) * eval_complexity_bound D y ^ (m + 1) * eval_complexity_bound D (Function.update u i (g / (x b ^ c * eval_complexity_bound D y ^ m)))) := by
  refine forall_and.1 fun O => imp_and.1 fun o => ?_
  rcases dvd_of_locally_bounded_ratio k K f.fg σ z D f O o with t | ⟨v, j, d, p⟩
  · have : ∀ a, EtaleSolution D O (m + 2) a (ht x O ^ (c + 4 * Fintype.card σ)) := fun a => by
      have := ((t 1).pow (m + 1)).mul (t a)
      simp only [one_pow, one_mul, mul_one] at this
      exact this.mono (one_le_pow_of_one_le' (one_le_height _ _) _)
    exact ⟨this _, this _⟩
  obtain ⟨eventually_zero_of_wronskian_eq_zero, D', -, ch, valuation_specialization_of_integral_generator⟩ := exists_map_of_projective_relations exists_homogeneous_of_bounded_polynomial aev_100 f d p
  have is_term_eval_section := fun m g γ => (finite_bound_of_analytic_condition k K f.fg σ z D f O o).2.1 v j m g γ d p
  obtain ⟨X, -, first_variable_not_mem_ideal, hX⟩ := exists_valuation_eq_height x O
  have six_row_relation_term : 0 < O.valuation X := (Valuation.pos_iff _).2 first_variable_not_mem_ideal
  have mem_span_variables_of_constant_coeff_zero : ∀ l, x l / X ∈ O := fun l => (O.valuation_le_one_iff _).1 (by rw [map_div₀, div_le_one₀ six_row_relation_term, hX]; exact log_height_le_of_comparison _ _ l)
  have key : ∀ m c g, EtaleSolution D O m g (ht x O ^ c) ↔ g / (X ^ c * eval_complexity_bound D v ^ m) ∈ O := fun m c g => by
    rw [is_term_eval_section, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (mul_ne_zero (pow_ne_zero _ first_variable_not_mem_ideal) (pow_ne_zero _ eventually_zero_of_wronskian_eq_zero))), map_mul, map_pow, map_pow, hX]
  obtain ⟨η, hη⟩ : ∃ η, η = x b / X := ⟨_, rfl⟩
  have eta_pos : η ≠ 0 := hη ▸ div_ne_zero exi_122 first_variable_not_mem_ideal
  have h_mem_878 : η ∈ O := hη ▸ mem_span_variables_of_constant_coeff_zero b
  have q : ∀ a, ∀ s ∈ range fun l => x l / x b, η ^ 2 * D' a s ∈ O := by
    rintro a _ ⟨l, rfl⟩
    have := valuation_eval_degree_bound (valuation_specialization_of_integral_generator a) h_mem_878 (mem_span_variables_of_constant_coeff_zero l) eta_pos
    rwa [show x l / X / η = x l / x b by rw [hη, div_div_div_cancel_right₀ first_variable_not_mem_ideal]] at this
  have h_loc_17681 := homogeneous_gradient_estimate y (fun _ => η ^ 2) fun a j => q a _ (hy j)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul] at h_loc_17681
  have power_series_ideal_1 := (key _ _ _).1 (g_of_lefschetz_and_symmetric_operators O o)
  have filtration_height_data : x b = η * X := by rw [hη, div_mul_cancel₀ _ first_variable_not_mem_ideal]
  have eventually_eq_of_equal_invariants : eval_complexity_bound D' y ≠ 0 := right_ne_zero_of_mul (ch y ▸ wei_121)
  have e : g / (x b ^ c * eval_complexity_bound D y ^ m) = g / (X ^ c * eval_complexity_bound D v ^ m) * (η ^ (2 * Fintype.card σ * m) * (η ^ c * (η ^ (2 * Fintype.card σ) * eval_complexity_bound D' y) ^ m)⁻¹) := by
    rw [filtration_height_data, ch y, pow_mul η _ m]
    simp only [mul_pow]
    field_simp
  have h_mem_952 := homogeneous_gradient_estimate (D := D') (O := O) (Function.update u i (g / (x b ^ c * eval_complexity_bound D y ^ m))) (fun j => η ^ 2 * if j = i then η ^ (2 * Fintype.card σ) * eval_complexity_bound D' y /
      (η ^ (2 * Fintype.card σ * m) * (η ^ c * (η ^ (2 * Fintype.card σ) * eval_complexity_bound D' y) ^ m)⁻¹) else 1) fun a j => by
    by_cases h : j = i
    · rw [h, if_pos rfl, Function.update_self, e]
      exact eta_100 (valuation_specialization_of_integral_generator a) h_mem_878 h_loc_17681 power_series_ideal_1 eta_pos (mul_ne_zero (pow_ne_zero _ eta_pos) eventually_eq_of_equal_invariants) _ _ _
    · rw [if_neg h, mul_one, Function.update_of_ne h]
      exact q a _ (hu j h)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Finset.prod_const, Finset.card_univ, ← pow_mul] at h_mem_952
  rw [key, key, ch (Function.update _ _ _)]
  generalize eval_complexity_bound D' (Function.update u i (g / (x b ^ c * eval_complexity_bound D y ^ m))) = Z at h_mem_952 ⊢
  rw [filtration_height_data, ch y, show 4 * Fintype.card σ = 2 * Fintype.card σ * 2 by ring]
  rw [pow_mul η _ m] at h_mem_952
  generalize 2 * Fintype.card σ = n at *
  constructor
  · convert mul_mem power_series_ideal_1 (pow_mem h_loc_17681 2) using 1
    simp only [mul_pow, pow_add, pow_mul]
    field_simp
  · convert h_mem_952 using 1
    simp only [mul_pow, pow_add, pow_mul]
    field_simp
end UniformPoints_1.ValuationBasis
