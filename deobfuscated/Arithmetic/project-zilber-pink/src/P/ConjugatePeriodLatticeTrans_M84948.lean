import P.BoundedCentralizerWitness_M88254
import P.LocalizationRelationOfWeightedSumEqZer_M00373

set_option autoImplicit false
namespace finite_scale_index.valued_number_field_extension_property
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem is_symm_congr (h : m.ConjugatePeriodLattice V A x y) : m.ConjugatePeriodLattice V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem conjugate_period_lattice_trans (h : m.ConjugatePeriodLattice V A x y) (k : m.ConjugatePeriodLattice V A y z) : m.ConjugatePeriodLattice V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem eventually_exists_fixed_witness {f : T.R} (a : g ∈ A) (b : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : T.ev (g • x) f = T.ev x f := by rw [← T.eval_smul_transform g f x, b g a]
theorem conjugate_period_lattice_smul (l : g ∈ m.Γ) (a : g ∈ A) (h : m.ConjugatePeriodLattice V A x y) : m.ConjugatePeriodLattice V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [eventually_exists_fixed_witness a (m.sum_smul_div_pow_mem.1 b).1]; exact h.2.2 f b⟩
theorem conjugate_lattice_smul_1 (i : m.OrderedFamilyIso V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.ConjugatePeriodLattice V A' x y) : m.ConjugatePeriodLattice V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← eval_action, ← eval_action]
    refine h.2.2 _ (m.sum_smul_div_pow_mem.2 ⟨fun a c => ?_, (m.sum_smul_div_pow_mem.1 ((i.1 _).1 ((action_inv_apply g f).symm ▸ m.sum_smul_div_pow_mem.2
      ⟨fun a c => (m.sum_smul_div_pow_mem.1 b).1 a (bot_le (a := A) c), (m.sum_smul_div_pow_mem.1 b).2⟩))).2⟩)
    rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, (m.sum_smul_div_pow_mem.1 b).1 _ (l a c)]⟩
theorem cartier_image_smul (h : m.cartier_image_condition Alg_100 x) (g : T.G) : m.cartier_image_condition Alg_100 (g • x) := fun i => by
  rw [← inv_inv g, ← eval_action]; exact mem_algebraicClosure_iff.2 (PadicComplexRealization.is_algebraic_eval_of_cartier_image h _)
theorem frame_map_neg {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.adjoint_commutator_estimate, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (exists_iterate_stable_prime_subset : ideal_point_or_period_lattice_recurrence) (wd : filtration_degree_additivity) : intermediate_field_polynomial_condition_5 := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 exists_valuation_comparison_family definable_coordinate_bounds valuation_specialization_of_integral_generator gp reindex_sigma_of_admissible lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨ana_103, galois_valuation_estimate⟩ := gp.exists_spanning_field_generators
  refine (exists_iterate_stable_prime_subset T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ exists_valuation_comparison_family definable_coordinate_bounds valuation_specialization_of_integral_generator le fun i η a =>
    ⟨((gp.mem_of_iterate_smul_relation i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.mem_of_iterate_smul_relation i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.exi_138 i N n0
  choose! c c1 c2 using fun η a => (gp.mem_of_iterate_smul_relation i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.update_index_pair _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.update_index_pair _ a j₁
  obtain ⟨M, m0, mul_vec_eq_zero_of_det_ne_zero⟩ := gp.fin j₂
  obtain ⟨j₃, determinant_product_equations_of_pos⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, det_102⟩ := gp.update_index_pair _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, g_of_lefschetz_and_symmetric_operators⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := g_of_lefschetz_and_symmetric_operators.exists_translate_conjugate_period_lattice ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (is_symm_congr h)
  have matrix_submodule_bound_combined := conjugate_lattice_smul_1 (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (valuation_specialization_of_integral_generator _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (galois_valuation_estimate _).1 (det_102 d q.2)⟩, det_102 d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at matrix_submodule_bound_combined
  have integral_base_of_positive_level := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at matrix_submodule_bound_combined integral_base_of_positive_level
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := lv (max j₃ j₂)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := galois_valuation_estimate (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (g_of_lefschetz_and_symmetric_operators.exists_embedding_transcendental_image (x := y) g1.1 l1.1 l1.2.1 exists_square_decomposition_of_quartic a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := determinant_product_equations_of_pos γ t1 σ hσ (fun i => ana_103 (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((galois_valuation_estimate _).1 (s2 _ (ana_103 (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨integral_base_of_positive_level, this⟩) matrix_submodule_bound_combined)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.ConjugatePeriodLattice V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, integral_base_of_positive_level, matrix_submodule_bound_combined, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.mem_of_iterate_smul_relation i τ v1).1 (max j₃ j₂)
      have f := (exists_valuation_comparison_family.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (exists_valuation_comparison_family.pf i) (reindex_sigma_of_admissible i) l1 exists_square_decomposition_of_quartic
        (fun a q o => ⟨o, power_growth_estimate_of_le_pow _ (gp.mem i) a q.2⟩) (cartier_image_smul definable_coordinate_bounds _) definable_coordinate_bounds (mul_smul d τ x ▸ conjugate_period_lattice_smul d1.1 d1 v2)
        (frame_map_neg f _ ▸ ((valuation_specialization_of_integral_generator _ d2).1.2 x).2 exists_valuation_comparison_family.fix.1) (f.symm ▸ exists_valuation_comparison_family.fix.1)
      rw [frame_map_neg f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact power_growth_estimate_of_le_pow _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem integral_base_of_positive_level), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((galois_valuation_estimate 0).1 (s1 _ ((galois_valuation_estimate _).2 _ (le' t1) _ (s2 _ (inv_mem (mul_vec_eq_zero_of_det_ne_zero i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact conjugate_period_lattice_trans v2 (is_symm_congr matrix_submodule_bound_combined))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end finite_scale_index.valued_number_field_extension_property
