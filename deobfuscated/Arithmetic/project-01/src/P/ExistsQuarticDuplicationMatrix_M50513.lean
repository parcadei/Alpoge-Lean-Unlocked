import P.SublatticeShiftAndTailConditions_M24443

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.D.local_section_differentiability_condition
open MvPolynomial
variable {N n d a b : ℕ} {K : Type} [Field K]

theorem commute_adjoin_of_commute_pow {G : is_polynomial_map N K} (h : G.IsHomogeneous d) (n : ℕ) (q : is_polynomial_map N K) :
    homogeneousComponent (n + d) (q * G) = homogeneousComponent n q * G := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    have m := isHomogeneous_monomial (d := s) a rfl
    rw [homogeneousComponent_of_mem (m.mul h), homogeneousComponent_of_mem m]
    simp only [add_left_inj, ite_mul, zero_mul]
  | add p q a b => rw [add_mul, map_add, map_add, a, b, add_mul]

theorem exists_coordinate_completion (h : n + 1 ≤ N) (κ : Fin (N - (n + 1)) → Fin N) : ∃ μ : Fin (n + 1) → Fin N, μ.Injective ∧ ∀ i, μ i ∉ Set.range κ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ {i // ¬ i ∈ Set.range κ}) := Function.Embedding.nonempty_of_card_le (by
    have := Fintype.card_range_le κ
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin] at this ⊢
    refine Nat.le_sub_of_add_le ((Nat.add_le_add_left (le_trans (le_of_eq ?_) this) _).trans (by omega))
    exact Fintype.card_congr (Equiv.refl _))
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩

section
variable {O : ValuationSubring K} {I : Ideal (is_polynomial_map N K)} {P : Ideal (is_polynomial_map N O)} {E : ℕ} (p0 : P.IsPrime) (h_le_3982 : I.comap (map O.subtype) ≤ P)
  (pm : ∀ c : O, O.valuation c < 1 → C c ∈ P) (matrix_reduction_of_auxiliary_bounds : ∀ (f : is_polynomial_map N K) (m : ℕ), E ≤ m → f.IsHomogeneous m → f ∉ I →
    ∃ (c : K) (f₀ : is_polynomial_map N O), f₀.IsHomogeneous m ∧ f₀ ∉ P ∧ f - C c * map O.subtype f₀ ∈ I)
include p0 h_le_3982 pm matrix_reduction_of_auxiliary_bounds

theorem presentation_support_restriction (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {t u : is_polynomial_map N O} {T M : ℕ} (ht : t.IsHomogeneous T)
    (hu : u.IsHomogeneous M) (h_le_5781 : u ∉ P) (h : map O.subtype t ∈ I ⊔ Ideal.span {map O.subtype u}) (l : Fin N) :
    ∃ v, X l ^ (E + M) * t - v * u ∈ I.comap (map O.subtype) := by
  obtain ⟨j, h_arg_2332, _, hw, s⟩ := Submodule.mem_sup.1 h
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have k := hI _ (I.mul_mem_left (X l ^ (E + M)) h_arg_2332) (E + T + M)
  rw [eq_sub_of_add_eq s, mul_sub, ← mul_assoc, map_sub, commute_adjoin_of_commute_pow (hu.map _),
    homogeneousComponent_of_mem ((isHomogeneous_X_pow l (E + M)).mul (ht.map _)), ite_eq_left (by omega)] at k
  have wed_100 := homogeneousComponent_isHomogeneous (E + T) (X l ^ (E + M) * w)
  generalize homogeneousComponent (E + T) (X l ^ (E + M) * w) = v at k wed_100
  simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X]
  by_cases vanishing_ideal_1 : v ∈ I
  · exact ⟨0, by simpa using I.add_mem k (I.mul_mem_right (map O.subtype u) vanishing_ideal_1)⟩
  obtain ⟨c, v₀, -, v1, v2⟩ := matrix_reduction_of_auxiliary_bounds v _ le_self_add wed_100 vanishing_ideal_1
  have k := I.add_mem k (I.mul_mem_right (map O.subtype u) v2)
  rw [sub_mul, sub_add_sub_cancel] at k
  by_cases h_mem_1919 : c ∈ O
  · exact ⟨C ⟨c, h_mem_1919⟩ * v₀, by rwa [map_mul, map_C]⟩
  have c1 : O.valuation c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun q => h_mem_1919 ((O.valuation_le_one_iff c).1 q))
  have c2 : C c⁻¹ * C c = (1 : is_polynomial_map N K) := by rw [← C_mul, inv_mul_cancel₀ fun z : c = 0 => h_mem_1919 (z ▸ O.zero_mem), C_1]
  lift c⁻¹ to O using (O.valuation_le_one_iff _).1 c1.le with c'
  have := P.sub_mem (P.mul_mem_right (X l ^ (E + M) * t) (pm c' c1)) (h_le_3982 (show C c' * (X l ^ (E + M) * t) - v₀ * u ∈ _ by
    simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X, map_C, O.subtype_apply]
    convert I.mul_mem_left (C (c' : K)) k using 1
    linear_combination (map O.subtype v₀ * map O.subtype u) * c2))
  rw [sub_sub_cancel] at this
  exact ((p0.mem_or_mem this).elim v1 h_le_5781).elim

theorem exists_quartic_duplication_matrix (exists_subst_hom_preserving_constant : analytic_polynomial_condition_14) (gb : polynomial_system_jacobian_and_base_change) (cr : linear_system_solution_quot_size_bound) (ci : analytic_estimate_condition_2) (cl : field_extension_type) (m : IntegralProjectiveFamily n d a b I)
    (pr : I.IsPrime ∧ exists_nsmul_mem_lattice_span I = I ∧ ∀ l, X l ∉ I) (elimination_ideal : ∀ l, X l ∉ P) {q : ℕ} (G : Fin q → is_polynomial_map N O) (hG : ∀ j, (G j).IsHomogeneous d)
    (nN : n + 1 ≤ N) (product_coordinate_model_of_automorphic_norm : exists_nsmul_mem_lattice_span (gen G) = I.comap (map O.subtype)) (rk : polynomial_map_family_condition (N - (n + 1)) G)
    (trace_mul_nilpotent_eq_zero : ∀ (k : Type) [Field k] (φ : O →+* k), polynomial_map_family_bound (N - (n + 1)) (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))
    (matrix_map_mul_1 : ∀ (k : Type) [Field k] (φ : O →+* k) e (γ : map_111 N n a O) (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S',
      map φ (rel e γ (G ∘ ι) κ μ l l' S S') = rel e (fun l S => map φ (γ l S)) (eval_eq_zero_of_aeval_eq_zero_of_indep φ G ∘ ι) κ μ l l' S S')
    (sp : ∀ (k : Type) [Field k] (φ : O →+* k) (x : Fin N → k), x ≠ 0 → ∃ (k' : Type) (_ : Field k') (φ' : O →+* k') (x' : Fin N → k'),
      x' ≠ 0 ∧ (power_series_evaluation_condition (I.comap (map O.subtype)) φ' x' → power_series_evaluation_condition P φ' x') ∧ ∀ (f : is_polynomial_map N O) (m : ℕ), f.IsHomogeneous m → eval₂ φ x f = 0 →
        eval₂ φ' x' f = 0) : ∃ e γ, ExponentialIntegrabilityBounds n a b e (I.comap (map O.subtype)) γ := by
  classical
  have can := fun hI t u T M => presentation_support_restriction p0 h_le_3982 pm matrix_reduction_of_auxiliary_bounds hI (t := t) (u := u) (T := T) (M := M)
  generalize blo_104 : I.comap (map O.subtype) = J at product_coordinate_model_of_automorphic_norm sp h_le_3982 can ⊢
  replace blo_104 := blo_104.symm
  obtain ⟨differential_lie_comparison_reindex, h_loc_6023, h_arg_10101⟩ := pr
  obtain ⟨e₀, γ₀, c1⟩ := m.canonical
  have mem_prime_ideal_iff_dvd : J.map (map O.subtype) = I := blo_104 ▸ (cl N K K O O (RingHom.id _) I fun _ => rfl).1
  have extend_matrix_subspace : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G)) = I := by
    rw [((gb N O _ G).2.2.2 K O.subtype).1]
    refine le_antisymm (((exists_subst_hom_preserving_constant N K _).2.2.1 I ((Ideal.map_mono ((exists_subst_hom_preserving_constant N O _).1.trans product_coordinate_model_of_automorphic_norm.le)).trans mem_prime_ideal_iff_dvd.le)).trans h_loc_6023.le) ?_
    rw [← mem_prime_ideal_iff_dvd, ← product_coordinate_model_of_automorphic_norm]
    exact ((exists_subst_hom_preserving_constant N O _).2.2.2.2.2.2 K O.subtype).1
  have pt := (ci N n a b e₀ K _ _ _ (trace_mul_nilpotent_eq_zero K O.subtype) nN c1.1).1 (((exists_subst_hom_preserving_constant N K _).2.2.2.2.2.1 n a b e₀ _).1 (extend_matrix_subspace ▸ c1))
  have r1 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel e₀ γ₀ (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G ∘ ι) κ μ l l' S S' ∈ I := fun ι κ μ l l' S S' => by
    obtain ⟨r, h⟩ := (exists_subst_hom_preserving_constant N K (gen (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G))).2.2.2.2.1 _ (fun k _ φ x o => (pt k φ x o).2 ι κ μ l l' S S') l
    exact (differential_lie_comparison_reindex.mem_or_mem (differential_lie_comparison_reindex.mem_of_pow_mem r (((exists_subst_hom_preserving_constant N K _).1.trans extend_matrix_subspace.le) h))).resolve_left (h_arg_10101 l)
  have adjoin_image_eq_top_of_base_change : ∀ (k : Type) [Field k] (ψ : K →+* k) x, power_series_evaluation_condition I ψ x → ∃ l S, x l ≠ 0 ∧ eval₂ ψ x (γ₀ l S) ≠ 0 := fun k _ ψ x h_loc_3268 => by
    obtain ⟨l', S, ne⟩ := (pt k ψ x (((exists_subst_hom_preserving_constant N K _).2.2.2.1 k ψ x).1.1 (extend_matrix_subspace ▸ h_loc_3268))).1
    obtain ⟨w, c, -, -, c0, v⟩ := c1.2 k ψ x h_loc_3268.1 h_loc_3268.2
    obtain ⟨l, xl⟩ := Function.ne_iff.1 h_loc_3268.1
    rw [v] at ne
    exact ⟨l, S, xl, (v l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ xl)) (right_ne_zero_of_mul ne))⟩
  have ex : (Finset.univ.filter fun p : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ₀ p.1 p.2 ∉ I).Nonempty := by_contra fun no => by
    obtain ⟨r, h⟩ := (exists_subst_hom_preserving_constant N K I).2.2.2.2.1 1 (fun k _ φ x o => by_contra fun _ => by
      obtain ⟨l, S, -, ne⟩ := adjoin_image_eq_top_of_base_change k φ x o
      exact no ⟨(l, S), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z => ne (o.2 _ z)⟩⟩) ⟨0, by omega⟩
    exact h_arg_10101 _ (mul_one (X _ : is_polynomial_map N K) ▸ differential_lie_comparison_reindex.mem_of_pow_mem r h)
  have local_polynomial : ∀ l f, f ∉ I → X l ^ E * f ∉ I := fun l f h z => (differential_lie_comparison_reindex.mem_or_mem z).elim (fun z => h_arg_10101 l (differential_lie_comparison_reindex.mem_of_pow_mem _ z)) h
  choose! c f₀ f1 f2 map_ring_bifiltration_exp_mul_exp using fun (p : Fin N × (Fin a → Fin (n + 1) → Fin N)) h =>
    matrix_reduction_of_auxiliary_bounds _ _ le_self_add ((isHomogeneous_X_pow p.1 E).mul (c1.1 p.1 p.2)) (local_polynomial p.1 _ h)
  obtain ⟨p₀, m₀, exi_136⟩ := Finset.exists_max_image _ (fun p => O.valuation (c p)) ex
  replace m₀ := (Finset.mem_filter.1 m₀).2
  have c0 : c p₀ ≠ 0 := fun z => local_polynomial p₀.1 _ m₀ (by simpa [z] using map_ring_bifiltration_exp_mul_exp p₀ m₀)
  have mk : ∀ l S, ∃ g : is_polynomial_map N O, g.IsHomogeneous (E + e₀ + a * (n + 1) + b) ∧ X l ^ E * γ₀ l S - C (c p₀) * map O.subtype g ∈ I ∧
      ((l, S) = p₀ → g ∉ P) := fun l S => by
    by_cases h : γ₀ l S ∈ I
    · exact ⟨0, isHomogeneous_zero _ _ _, by rw [map_zero, mul_zero, sub_zero]; exact I.mul_mem_left _ h, fun z => (m₀ (z ▸ h)).elim⟩
    obtain ⟨t, exists_unique_adic_variable_lift⟩ := (O.valuation_le_iff _ _).1 (exi_136 (l, S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    refine ⟨C t * f₀ (l, S), ?_, ?_, fun z k => ?_⟩
    · simpa only [add_assoc] using (f1 (l, S) h).C_mul t
    · rw [map_mul, map_C, ← mul_assoc, ← C_mul, mul_comm (c p₀), O.subtype_apply, exists_unique_adic_variable_lift]
      exact map_ring_bifiltration_exp_mul_exp (l, S) h
    · rw [z] at exists_unique_adic_variable_lift
      rw [show t = 1 from Subtype.ext ((mul_eq_right₀ c0).1 exists_unique_adic_variable_lift), map_one, one_mul] at k
      exact f2 (l, S) h k
  choose γ bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using mk
  have r2 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel (E + e₀) γ (G ∘ ι) κ μ l l' S S' ∈ J := fun ι κ μ l l' S S' => by
    rw [blo_104, Ideal.mem_comap, matrix_map_mul_1, ← I.unit_mul_mem_iff_mem (c0.isUnit.map C)]
    have := r1 ι κ μ l l' S S'
    unfold rel at this ⊢
    generalize ∏ t, (Matrix.of fun i j => idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G ∘ ι) κ (μ i) (X (S' t j))).det = D' at this ⊢
    generalize ∏ t, (Matrix.of fun i j => idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G ∘ ι) κ (μ i) (X (S t j))).det = D at this ⊢
    convert I.add_mem (I.sub_mem (I.mul_mem_left (X l ^ E * X l' ^ E) this) (I.mul_mem_left (X l' ^ (E + e₀) * D') (definable_formula_exists_arrays l S)))
      (I.mul_mem_left (X l ^ (E + e₀) * D) (definable_formula_exists_arrays l' S')) using 1
    ring
  have g2 : ∀ (k : Type) [Field k] (ψ : K →+* k) x, power_series_evaluation_condition I ψ x → ∃ l S, eval₂ (ψ.comp O.subtype) x (γ l S) ≠ 0 := fun F _ ψ x o => by
    obtain ⟨l, S, xl, ne⟩ := adjoin_image_eq_top_of_base_change F ψ x o
    refine ⟨l, S, fun z => ?_⟩
    have := o.2 _ (definable_formula_exists_arrays l S)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_map, z, mul_zero, sub_zero, eval₂_pow, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) ne this
  have nz : ∀ (k : Type) [Field k] (φ : O →+* k) x, power_series_evaluation_condition (gen G) φ x → ∃ l S, eval₂ φ x (γ l S) ≠ 0 := fun F _ φ' x' h_mem_741 => by
    by_contra no
    obtain ⟨F, _, φ, x, x0, h_loc_7324, z⟩ := sp F φ' x' h_mem_741.1
    replace h_mem_741 := ((gb N O _ G).1 F φ x).1.2 ⟨x0, fun j => z _ _ (hG j) (h_mem_741.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩
    have o : power_series_evaluation_condition J φ x := product_coordinate_model_of_automorphic_norm ▸ ((exists_subst_hom_preserving_constant N O _).2.2.2.1 F φ x).1.2 h_mem_741
    replace h_loc_7324 := h_loc_7324 o
    obtain ⟨ι, κ, ne⟩ := rk F φ x h_mem_741
    obtain ⟨μ, μ1, μ2⟩ := exists_coordinate_completion nN κ
    obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
    replace xl : x l ≠ 0 := xl
    have add_le_mul_add_div : ∀ l' S', ∃ D, X l ^ (E + e₀) * (row_100 G ι κ ^ (n + 1)) ^ a * γ l' S' - D * γ l (fun _ => μ) ∈ J := fun l' S' => ⟨_, by
      have := r2 ι κ μ l' l S' fun _ => μ
      have dg : (Matrix.of fun i j => idempotent_lift_bound (G ∘ ι) κ (μ i) (X (μ j))) = Matrix.diagonal fun _ => row_100 G ι κ := Matrix.ext fun i j => by
        rw [Matrix.of_apply, (cr N _ O _ κ _).2.2.1 _ (μ2 j), Matrix.diagonal_apply]
        exact if_congr (μ1.eq_iff.trans eq_comm) rfl rfl
      unfold rel at this
      rwa [Finset.prod_const, dg, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this⟩
    have u0 : eval₂ φ x (γ l fun _ => μ) = 0 := z _ _ (bracket_quadratic_form_le _ _) (by_contra fun c => no ⟨_, _, c⟩)
    have u1 := bracket_quadratic_form_le l fun _ => μ
    generalize γ l (fun _ => μ) = u at add_le_mul_add_div u0 u1
    have hu : u ∉ P := fun c => by
      obtain ⟨D, r⟩ := add_le_mul_add_div p₀.1 p₀.2
      have := add_mem (h_le_3982 r) (Ideal.mul_mem_left _ D c)
      rw [sub_add_cancel] at this
      exact (p0.mem_or_mem this).elim (fun c => (p0.mem_or_mem c).elim (fun c => elimination_ideal l (p0.mem_of_pow_mem _ c))
        fun c => ne (h_loc_7324.2 _ (p0.mem_of_pow_mem _ (p0.mem_of_pow_mem _ c)))) (eva_104 _ _ rfl)
    obtain ⟨r, hr⟩ := (exists_subst_hom_preserving_constant N K (I ⊔ Ideal.span {map O.subtype u})).2.2.2.2.1 (map O.subtype (X l * row_100 G ι κ))
      (fun F' _ ψ y o' => by_contra fun c => by
        rw [eval₂_map, eval₂_mul, eval₂_X] at c
        obtain ⟨l', S', ne'⟩ := g2 F' ψ y ⟨o'.1, fun f h => o'.2 f (Ideal.mem_sup_left h)⟩
        obtain ⟨D, r⟩ := add_le_mul_add_div l' S'
        have := o'.2 _ (Ideal.mem_sup_left (Ideal.mem_comap.1 (blo_104.le r)))
        have mem_subfield_of_algebraic_sequence := o'.2 _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        rw [eval₂_map] at this mem_subfield_of_algebraic_sequence
        rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, mem_subfield_of_algebraic_sequence, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_pow, eval₂_X] at this
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul c))
          (pow_ne_zero _ (pow_ne_zero _ (right_ne_zero_of_mul c)))) ne' this) l
    obtain ⟨v, t⟩ := can (extend_matrix_subspace ▸ ((gb N K _ _).2.1 _ fun j => (hG j).map O.subtype).2.1) _ u _ _
      (((isHomogeneous_X _ l).mul ((isHomogeneous_X _ l).mul ((gb N O _ G).2.2.1 d _ hG ι κ))).pow r) u1 hu
      (by rwa [map_pow, map_mul, map_X]) l
    have := o.2 _ t
    rw [eval₂_sub, eval₂_mul, eval₂_mul, u0, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_mul, eval₂_mul, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) (pow_ne_zero _ (mul_ne_zero xl (mul_ne_zero xl ne))) this
  refine ⟨E + e₀, γ, product_coordinate_model_of_automorphic_norm ▸ ((exists_subst_hom_preserving_constant N O _).2.2.2.2.2.1 n a b _ γ).2 ⟨bracket_quadratic_form_le, fun k _ φ x x0 h => ?_⟩⟩
  have evr_100 := ((exists_subst_hom_preserving_constant N O (gen G)).2.2.2.2.2.2 k φ).2.1
  rw [← ((gb N O _ G).2.2.2 k φ).1] at evr_100
  obtain ⟨w, s, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ := ((ci N n a b _ k _ _ _ (trace_mul_nilpotent_eq_zero k φ) nN fun l S => (bracket_quadratic_form_le l S).map φ).2 fun F _ ψ y o => by
    have o := (evr_100 F ψ y).1.1 o
    simp only [← matrix_map_mul_1, eval₂_map]
    exact ⟨nz F _ y o, fun ι κ μ l l' S S' => (((exists_subst_hom_preserving_constant N O _).2.2.2.1 F _ y).1.2 o).2 _ (product_coordinate_model_of_automorphic_norm.ge (r2 ι κ μ l l' S S'))⟩).2 k (RingHom.id k) x x0
      ((evr_100 k (RingHom.id k) x).1.2 ⟨x0, h⟩).2
  exact ⟨w, s, tez_100, twm_100.trans ((evr_100 k (RingHom.id k) x).2 ⟨x0, h⟩), analytic_tensor_entry, fun l S => (eval₂_map φ x (RingHom.id k) _).symm.trans (invariant_period_coefficient l S)⟩
end

end ProjectiveVarieties_1.D.local_section_differentiability_condition
