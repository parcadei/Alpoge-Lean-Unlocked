import P.IsHypersurfacePresentation_M09621

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PrimitiveRecursiveFunction
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.ConvexCoordinateChart.period_endomorphism_algebra Primrec
theorem mem_det_transform_zero_iff (t u : ℕ → ℂ) (n : ℕ) : exists_iterate_close_to_constant t u (2 * n) = t n := by rw [exists_iterate_close_to_constant, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem interleave_odd_1 (t u : ℕ → ℂ) (n : ℕ) : exists_iterate_close_to_constant t u (2 * n + 1) = u n := by rw [exists_iterate_close_to_constant, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem homogeneous_span_bound_of_nullstellensatz : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem alg_hom_eq_of_separable_pow (L : ArithmeticGraphSystem) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.exists_polynomial_lift_with_support _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (homogeneous_span_bound_of_nullstellensatz.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (homogeneous_span_bound_of_nullstellensatz.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → exists_iterate_close_to_constant t u (2 * p k) = exists_iterate_close_to_constant t u (2 * q k) + exists_iterate_close_to_constant t u (2 * 0 + 1)) ↔ _
  simp only [mem_det_transform_zero_iff, interleave_odd_1]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} (h : DifferentialLieComparison Γ Δ σ) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)]
include h
theorem valuation_map_reindex : DifferentialLieComparison (Γ.valuation_nat_eq_one_of_comap_eq ι) (Δ.valuation_nat_eq_one_of_comap_eq fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, function_subring_on, hg⟩, v, complex_coordinate_components, wed_100⟩ := h
  refine ⟨e, ⟨g, function_subring_on, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (homogeneous_span_bound_of_nullstellensatz.comp (complex_coordinate_components.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show exists_iterate_close_to_constant (Γ.arr (σ z.1)) _ n = exists_iterate_close_to_constant (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, mem_det_transform_zero_iff, exists_iterate_close_to_constant, if_pos c, wed_100]
    rfl
  · rw [if_neg c, exists_iterate_close_to_constant, exists_iterate_close_to_constant, if_neg c, if_neg c]
theorem definable_formula_comp {P : Γ.α → Prop} (p : DefinableFormula Γ P) : DefinableFormula Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, function_subring_on, hg⟩, v, complex_coordinate_components, wed_100⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.exists_polynomial_lift_with_support P' g v (e.symm.subst (motive := fun L : ArithmeticGraphSystem => L.G P') a) function_subring_on complex_coordinate_components, fun x => (b _).trans (congrArg₂ P' (hg x) (wed_100 x)).to_iff⟩
theorem is_term_comp {F : Γ.α → ℂ} (p : IsTerm Γ F) : IsTerm Δ fun b => F (σ b) := definable_formula_comp (valuation_map_reindex h fun _ => Unit) p
theorem hypersurface_presentation_reindex_1 {v : ∀ a, ι a} (p : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, function_subring_on, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp function_subring_on, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem derivation_compatibility_of_realizations : nested_polynomial_condition := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (homogeneous_span_bound_of_nullstellensatz.comp snd).to₂, fun z => funext fun n => (mem_det_transform_zero_iff _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, alg_hom_eq_of_separable_pow Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (homogeneous_span_bound_of_nullstellensatz.comp (succ.comp (homogeneous_span_bound_of_nullstellensatz.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, hypersurface_presentation_reindex_1 h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, valuation_map_reindex h ι, fun P => definable_formula_comp h, fun F => is_term_comp h, ?_, ?_,
      fun v => hypersurface_presentation_reindex_1 h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, hypersurface_presentation_reindex_1 h _ a, fun x => b _⟩, is_term_comp (valuation_map_reindex h ι) c⟩⟩⟩
  · simp only [mem_det_transform_zero_iff, interleave_odd_1, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, complex_coordinate_components, wed_100⟩ := h.2.2
    obtain ⟨-, ⟨g, function_subring_on, hg⟩, w, exists_uniform_valuation_bound_of_is_algebraic, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (exists_uniform_valuation_bound_of_is_algebraic.comp fst (complex_coordinate_components.comp (function_subring_on.comp fst) snd)).to₂, fun b => (wed_100 _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, function_subring_on, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp function_subring_on pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, function_subring_on, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp function_subring_on, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, function_subring_on, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp function_subring_on, pm.comp₂ (function_subring_on.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end estimate_le_of_index_le.PrimitiveRecursiveFunction
