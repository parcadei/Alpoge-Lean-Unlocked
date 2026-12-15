import P.BihomogeneousAtlasHypotheses_M32477
import P.MapAevalEqZeroOfKerLe_M88632

set_option autoImplicit false
open MvPolynomial ProjectiveVarieties_1.D.height_condition_finitely_generated_subfield

namespace ProjectiveVarieties_1.D

theorem polynomial_condition_of_bihomogeneous_atlas : BihomogeneousAtlasHypotheses → finite_rational_specialization_values := by
  classical
  intro _ μ ι K _ _ _ s a ψ Γ T ⟨⟨e, he⟩, d, g_of_lefschetz_and_symmetric_operators⟩ fg E _ _ p x τ top affine_lie_morphism_of_torsion_fixed
  have eval_sum_eq_zero_map : ∀ (L : Type) [Field L] [CharZero L] (y : ι → L) γ P, eval γ (G a y P) = aeval (eventually_analytic_orbit_relation a γ y) P := fun L _ _ => ev a
  obtain ⟨q, u, w, u0, tez_100, twm_100, group_action_of_lie_data⟩ := affine_lie_morphism_of_torsion_fixed K (insert 2⁻¹ T) fg
  by_cases st : ∀ P, aeval x P = 0 → G a x P = 0
  swap
  · obtain ⟨P, p0, n⟩ := not_forall₂.1 st
    obtain ⟨β, n⟩ := ne_zero_iff.1 n
    refine ⟨(exists_uniform_factorial_threshold a P).coeff β, u, fun i => w (.inl i), by rw [map_mul, ← co]; exact mul_ne_zero n u0, tez_100,
      Set.finite_empty.subset fun v ⟨S, o, sl, y, m, h, _⟩ => h ?_⟩
    rw [map_mul, ← co, exists_linear_map_of_period_uniformization d (R := G a y P) fun γ k => (eval_sum_eq_zero_map K y _ P).trans (sl _ ((o.1 y m).1 γ k) P p0)]
    exact zero_mul _
  refine ⟨1, u, fun i => w (.inl i), by rwa [one_mul], tez_100, (group_action_of_lie_data.image (· ∘ Sum.inl)).subset fun v ⟨S, o, sl, y, m, h, wed_100⟩ =>
    ⟨fun i => aeval y (w i) / aeval y u, fun O t => ?_, (funext wed_100).symm⟩⟩
  rw [one_mul] at h
  obtain ⟨y', m', g'⟩ := o.2 O fun c k => t c (Finset.mem_insert_of_mem k)
  obtain ⟨l, hl⟩ := g'.2
  have analytic_at_of_local_condition : aeval x (ψ l) ≠ 0 := fun z => by
    rw [sl y' m' _ z, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨q', u', w', a0, a1, -, a2⟩ := affine_lie_morphism_of_torsion_fixed E (insert 2⁻¹ ({aeval x (ψ l), (aeval x (ψ l))⁻¹} ∪ Finset.univ.image x))
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, top]⟩
  have exists_uniform_adjoint_residual_bound := fun i => low he top st (Set.forall_mem_range.2 fun b => ⟨w' (.inl b), u', a0, a1 b, fin he d a0 (a2.image (· (.inl b))) fun γ k n =>
    ⟨fun i => eval (Rat.cast ∘ γ) (G a x (w' i)) / eval (Rat.cast ∘ γ) (G a x u'), fun O t => by
      have joint_or_coordinate_function : ∀ i, x i ∈ O := fun i => t _ (by simp)
      simp only [eval_sum_eq_zero_map] at n ⊢
      refine ⟨_, fun P z => (eval_sum_eq_zero_map E x _ P).symm.trans ((congrArg _ (st P z)).trans (map_zero _)), n, g_of_lefschetz_and_symmetric_operators E O x (t _ (Finset.mem_insert_self _ _)) ⟨joint_or_coordinate_function, l, ?_⟩ γ k,
        fun i => (mul_div_cancel₀ _ n).symm⟩
      have evr_100 := (O.valuation_le_one_iff _).2 (t (aeval x (ψ l))⁻¹ (by simp))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 analytic_at_of_local_condition))] at evr_100
      exact ((O.valuation_le_one_iff _).2 (t _ (by simp))).antisymm evr_100, rfl⟩⟩) u0 (twm_100 i)
  obtain ⟨γ₀, e₀⟩ := (o.1 y' m').2 y m
  obtain ⟨γ, k, n⟩ := not_forall₂.1 (mt (exists_linear_map_of_period_uniformization d (R := G a y' u)) fun z => h (by rw [e₀, ← eval_sum_eq_zero_map, z, map_zero]))
  rw [eval_sum_eq_zero_map] at n
  have m₂ := (o.1 y' m').1 γ k
  refine ⟨_, sl _ m₂, n, g_of_lefschetz_and_symmetric_operators K O y' (t _ (Finset.mem_insert_self _ _)) g' γ k, fun i => ?_⟩
  obtain ⟨γ₁, e₁⟩ := (o.1 y m).2 _ m₂
  have := congrArg (eval γ₁) ((exists_uniform_adjoint_residual_bound i).map_aeval_eq_zero_of_ker_le a (sl y m))
  rw [map_mul, map_mul, eval_C, eval_C, eval_sum_eq_zero_map, eval_sum_eq_zero_map, ← e₁] at this
  beta_reduce
  rw [← mul_div_assoc, eq_div_iff h, mul_comm, this, mul_comm]

end ProjectiveVarieties_1.D
