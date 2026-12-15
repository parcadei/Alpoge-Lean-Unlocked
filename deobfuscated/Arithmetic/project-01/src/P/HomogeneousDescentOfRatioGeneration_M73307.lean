import P.DerivationEmbeddingInvariance_M29818

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.SubmoduleFiltration
open Submodule Set
open Fintype (card)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {y : σ → K} {D : σ → Derivation k K K} (intermediate_valuation_condition_holds_4 : intermediate_valuation_condition_7) (exists_map_of_commuting_action : OrthogonalTripotentDecomposition y D)
  {μ : ValuationSubring K → ℕ} {m m' : ℕ} {g g' : K}
include intermediate_valuation_condition_holds_4 exists_map_of_commuting_action
theorem definable_matrix_mul_eq_one (a : ConvexEquivariantParametrization D μ m (fun _ => 1) g) (b : ConvexEquivariantParametrization D μ m' (fun _ => 1) g') : ConvexEquivariantParametrization D μ (m + m') (fun _ => 1) (g * g') := by
  simpa only [mul_one] using ((intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ m _).2.2 g a).1 m' _ g' b
theorem parametrization_mono_degree {n n' : ℕ} (a : ConvexEquivariantParametrization D (fun _ => max n 1) m (fun _ => 1) g) (h : n ≤ n') : ConvexEquivariantParametrization D (fun _ => max n' 1) m (fun _ => 1) g :=
  ((intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action _ m _).2.2 g a).2.1 _ _ fun _ => ⟨le_rfl, .inr ⟨by omega, by omega⟩⟩
theorem up (finite_bound_of_analytic_condition : etale_solution_closure_laws) (h : ∀ β ∈ insert 1 (range y), ConvexEquivariantParametrization D μ m (fun _ => 1) (g * β ^ (2 * card σ))) : ConvexEquivariantParametrization D μ (m + 1) (fun _ => 1) g := by
  have h1 : ConvexEquivariantParametrization D μ m (fun O => (ht y O ^ (2 * card σ))⁻¹) g := fun O o π u => by
    obtain ⟨β, b, exi_122, e⟩ := exists_valuation_eq_height (b := y) (O := O)
    have := (h β b O o π u).smul (g' := (β ^ (2 * card σ))⁻¹) (γ' := (ht y O ^ (2 * card σ))⁻¹) (by rw [map_inv₀, map_pow, e, mul_one])
    rwa [mul_comm g, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ exi_122)] at this
  have h2 := ((intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ m _).2.2 g h1).1 1 _ 1 ((intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ 1 _).2.1 1 fun O o => (finite_bound_of_analytic_condition k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action O o).1)
  rw [mul_one] at h2
  exact fun O o π u => (h2 O o π u).mono (inv_mul_cancel₀ (pow_ne_zero _ (dot_one_pos_of_nonneg y O).ne')).le
theorem differential_bound_of_chart_power (finite_bound_of_analytic_condition : etale_solution_closure_laws) (m0 : 0 < m) {n M c : ℕ} {s : Fin n → K} {x : Fin M → K} {θ : K} (hs : ∀ i, ConvexEquivariantParametrization D μ m (fun _ => 1) (s i) ∧ derivation_order_condition D m (s i)) (hx : ∀ i, θ * x i ∈ map_aeval_eq_zero_of_ker_le k s ^ c)
    (yx : insert 1 (range y) ⊆ range x) : (∀ a, ∀ g ∈ span k {θ ^ a} * map_aeval_eq_zero_of_ker_le k s * map_aeval_eq_zero_of_ker_le k x ^ a, ConvexEquivariantParametrization D μ (m * (c * a + 1)) (fun _ => 1) g ∧ derivation_order_condition D (m * (c * a + 1)) g) ∧
      ∀ l c' j w, 2 * card σ * j + c' ≤ l → w = c * m * l + j → 0 < w → ∀ g ∈ span k {θ ^ l} * map_aeval_eq_zero_of_ker_le k x ^ c', ConvexEquivariantParametrization D μ w (fun _ => 1) g ∧ derivation_order_condition D w g := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Submodule k K, ∀ w g, g ∈ U w ↔ ConvexEquivariantParametrization D μ w (fun _ => 1) g ∧ ConvexEquivariantParametrization D (fun _ => max w 1) w (fun _ => 1) g := by
    choose A hA using fun μ w => (intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ w fun _ => 1).1
    exact ⟨fun w => A μ w ⊓ A (fun _ => max w 1) w, fun w g => mem_inf.trans (and_congr (hA _ _ _) (hA _ _ _))⟩
  have kl : ∀ w > 0, ∀ g, g ∈ U w ↔ ConvexEquivariantParametrization D μ w (fun _ => 1) g ∧ derivation_order_condition D w g := fun w h g => by rw [hU, max_eq_left (show 1 ≤ w from h), derivation_order_condition]
  have scaled_det_eq_of_mem_span : ∀ {A B : Submodule k K} {w w'}, A ≤ U w → B ≤ U w' → A * B ≤ U (w + w') := fun p q => mul_le.2 fun a ha b hb =>
    (hU _ _).2 ⟨definable_matrix_mul_eq_one intermediate_valuation_condition_holds_4 exists_map_of_commuting_action ((hU _ _).1 (p ha)).1 ((hU _ _).1 (q hb)).1,
      definable_matrix_mul_eq_one intermediate_valuation_condition_holds_4 exists_map_of_commuting_action (parametrization_mono_degree intermediate_valuation_condition_holds_4 exists_map_of_commuting_action ((hU _ _).1 (p ha)).2 (Nat.le_add_right _ _)) (parametrization_mono_degree intermediate_valuation_condition_holds_4 exists_map_of_commuting_action ((hU _ _).1 (q hb)).2 (Nat.le_add_left _ _))⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {A : Submodule k K} {w}, A ≤ U w → ∀ e, A ^ e ≤ U (e * w) := fun p e => by
    induction e with
    | zero =>
      have : ∀ μ, ConvexEquivariantParametrization D μ 0 (fun _ => 1) 1 := fun μ => (intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ 0 _).2.1 1 fun O _ => vanishing_of_opposite_linear_forms.2 (map_one _).le
      rw [pow_zero, zero_mul]
      exact one_le.2 ((hU _ _).2 ⟨this _, this _⟩)
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact scaled_det_eq_of_mem_span ih p
  have s1 : map_aeval_eq_zero_of_ker_le k s ≤ U m := span_le.2 (range_subset_iff.2 fun i => (kl m m0 _).2 (hs i))
  have x0 : ∀ β ∈ range x, θ * β ∈ U (c * m) := forall_mem_range.2 fun i => exists_uniform_valuation_bound_of_is_algebraic s1 c (hx i)
  have x1 : span k {θ} * map_aeval_eq_zero_of_ker_le k x ≤ U (c * m) := by
    rw [map_aeval_eq_zero_of_ker_le, span_mul_span]
    exact span_le.2 (by rintro _ ⟨_, rfl, β, b, rfl⟩; exact x0 β b)
  have t1 : span k {θ} ≤ U (c * m) := (span_singleton_le_iff_mem _ _).2 (mul_one θ ▸ x0 1 (yx (.inl rfl)))
  have h_exists_141 : ∀ e, span k {θ ^ e} = span k {θ} ^ e := fun e => by rw [span_pow, singleton_pow]
  have t2 : span k {θ} ^ (2 * card σ) ≤ U (2 * card σ * (c * m) + 1) := by
    have : ∀ β ∈ insert 1 (range y), θ ^ (2 * card σ) * β ^ (2 * card σ) ∈ U (2 * card σ * (c * m)) := fun β b => by
      rw [← mul_pow]
      exact exists_uniform_valuation_bound_of_is_algebraic le_rfl _ (pow_mem_pow _ (x0 β (yx b)) _)
    rw [← h_exists_141, span_singleton_le_iff_mem, hU]
    exact ⟨up intermediate_valuation_condition_holds_4 exists_map_of_commuting_action finite_bound_of_analytic_condition fun β b => ((hU _ _).1 (this β b)).1, up intermediate_valuation_condition_holds_4 exists_map_of_commuting_action finite_bound_of_analytic_condition fun β b => parametrization_mono_degree intermediate_valuation_condition_holds_4 exists_map_of_commuting_action ((hU _ _).1 (this β b)).2 (Nat.le_succ _)⟩
  refine ⟨fun a g h => (kl _ (Nat.mul_pos m0 (Nat.succ_pos _)) g).1 ?_, fun l c' j w hl e wei_121 g h => (kl w wei_121 g).1 ?_⟩
  · rw [h_exists_141, show span k {θ} ^ a * map_aeval_eq_zero_of_ker_le k s * map_aeval_eq_zero_of_ker_le k x ^ a = map_aeval_eq_zero_of_ker_le k s * (span k {θ} * map_aeval_eq_zero_of_ker_le k x) ^ a by ring] at h
    exact (show m + a * (c * m) = m * (c * a + 1) by ring) ▸ scaled_det_eq_of_mem_span s1 (exists_uniform_valuation_bound_of_is_algebraic x1 a) h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [h_exists_141, show span k {θ} ^ (2 * card σ * j + c' + r) * map_aeval_eq_zero_of_ker_le k x ^ c' = span k {θ} ^ r * (span k {θ} ^ (2 * card σ)) ^ j * (span k {θ} * map_aeval_eq_zero_of_ker_le k x) ^ c' by ring] at h
    exact (show r * (c * m) + j * (2 * card σ * (c * m) + 1) + c' * (c * m) = w by rw [e]; ring) ▸ scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span (exists_uniform_valuation_bound_of_is_algebraic t1 r) (exists_uniform_valuation_bound_of_is_algebraic t2 j)) (exists_uniform_valuation_bound_of_is_algebraic x1 c') h
theorem homogeneous_descent_of_ratio_generation (h : TorsionUniformization_1 D μ) : ∃ m > 0, ∃ (n : ℕ) (s : Fin n → K), s ≠ 0 ∧ (∀ i, ConvexEquivariantParametrization D μ m (fun _ => 1) (s i) ∧ derivation_order_condition D m (s i)) ∧ ideal_set_condition k (range s) := by
  obtain ⟨S, hS⟩ := exists_map_of_commuting_action.fg
  obtain ⟨n, x, -, hx⟩ := (S.finite_toSet.insert 1).fin_param
  obtain ⟨m, m0, g, symmetric_shear_conjugation, h⟩ := h n x
  obtain ⟨o, ho⟩ : 1 ∈ range x := hx.ge (.inl rfl)
  refine ⟨m, m0, n, fun i => g * x i, fun e => symmetric_shear_conjugation (by simpa [ho] using congrFun e o), fun i => h _ (.inr ⟨i, rfl⟩), top_unique (hS.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a p => ?_))⟩
  obtain ⟨i, rfl⟩ : a ∈ range x := hx.ge (.inr p)
  exact ⟨_, ⟨i, rfl⟩, _, ⟨o, rfl⟩, by simp only [ho, mul_one, mul_div_cancel_left₀ _ symmetric_shear_conjugation]⟩
theorem exists_fg_parametrization_submodule (fin : complex_family_condition) {n : ℕ} {x : Fin n → K} (hx : ∀ O, DualDerivationBasis k O → (∀ i, x i ∈ O) → μ O = 1) (m : ℕ) : ∃ V : Submodule k K, V.FG ∧ ∀ g, g ∈ V ↔ ConvexEquivariantParametrization D μ m (fun _ => 1) g := by
  obtain ⟨V, hV⟩ := (intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ m fun _ => 1).1
  obtain ⟨δ, d0, c, n, ν, h⟩ := fin k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action _ x
  exact ⟨V, ((((fg_span ((finite_range y).insert 1)).pow (c * (m + m + 1))).mul (coordinate_chart_fg ν)).map (LinearMap.mulLeft k (δ ^ (m + m + 1))⁻¹)).of_le fun g p =>
    ⟨_, h m m g (by simpa only [one_mul] using ((intermediate_valuation_condition_holds_4 k K exists_map_of_commuting_action.fg σ y D exists_map_of_commuting_action μ m _).2.2 g ((hV g).1 p)).2.2 _ x hx), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩, hV⟩
omit exists_map_of_commuting_action
variable {Ω R κ τ I : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ν : filtered_power_submodule Ω R} {t : τ → Ω} {z : κ → R}
  [Algebra Ω K] [Fintype I] [DecidableEq I] {ι : I → R →ₐ[Ω] K} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω}
theorem embedding_representation_bound_span {S : Set K} (h : ∀ f ∈ S, embedding_representation_bound k ν t z ι m c b f) (p : g ∈ span k S) : embedding_representation_bound k ν t z ι m c b g := fun D a => by
  obtain ⟨U, hU⟩ := (intermediate_valuation_condition_holds_4 k K a.fg _ _ D a (ν I K ι) m fun O => ht (algebraMap Ω K ∘ b) O ^ c).1
  exact (hU g).1 (span_le.2 (fun f q => (hU f).2 (h f q D a)) p)
omit intermediate_valuation_condition_holds_4 [CharZero k] in
theorem growth_subalgebra_mono (h : embedding_representation_bound k ν t z ι m c b g) (p : c ≤ c') (q : range b ⊆ range b') : embedding_representation_bound k ν t z ι m c' b' g := fun D a O o π u =>
  (h D a O o π u).mono ((pow_le_pow_left' (log_height_monomials_le_1 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (one_le_height _ _) p))
end UniformBounds_1.SubmoduleFiltration
