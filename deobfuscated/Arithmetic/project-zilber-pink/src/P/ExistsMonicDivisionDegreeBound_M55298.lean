import P.ExistsMonicDivisionDegreeBound_M57049

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PrimeToLevelData
open Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {p : E} {F G : E → ℂ} {x : ι} {σ : ℂ ≃+* ℂ}

theorem iterated_deriv_append_1 (u w : List ι) : tendsto_diagonal_of_uniform V (u ++ w) F = tendsto_diagonal_of_uniform V u (tendsto_diagonal_of_uniform V w F) := List.foldr_append
theorem germ_congr_of_eventually_eq (h : F =ᶠ[𝓝 p] G) : exists_monic_division_degree_bound V x F =ᶠ[𝓝 p] exists_monic_division_degree_bound V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => by rw [exists_monic_division_degree_bound, exists_monic_division_degree_bound, e]
theorem diagonal_limit_congr (h : F =ᶠ[𝓝 p] G) (w : List ι) : tendsto_diagonal_of_uniform V w F =ᶠ[𝓝 p] tendsto_diagonal_of_uniform V w G := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact germ_congr_of_eventually_eq ih
theorem constant_division_term_eq_zero (a : ℂ) : exists_monic_division_degree_bound V x (fun _ => a) = 0 := funext fun q => by simp [exists_monic_division_degree_bound]
theorem eventually_transform_add_1 (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : exists_monic_division_degree_bound V x (F + G) =ᶠ[𝓝 p] exists_monic_division_degree_bound V x F + exists_monic_division_degree_bound V x G :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [exists_monic_division_degree_bound, fderiv_add h.1.differentiableAt h.2.differentiableAt]; rfl
theorem deriv_mul_eventually (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : exists_monic_division_degree_bound V x (F * G) =ᶠ[𝓝 p] F * exists_monic_division_degree_bound V x G + G * exists_monic_division_degree_bound V x F :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [exists_monic_division_degree_bound, fderiv_mul h.1.differentiableAt h.2.differentiableAt]; rfl
theorem analytic_at_directional_operator (v : AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) : AnalyticAt ℂ (exists_monic_division_degree_bound V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ a.fderiv v
theorem analytic_at_iterated_directional_derivative (v : ∀ x, AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (tendsto_diagonal_of_uniform V w F) p := by
  induction w with
  | nil => exact a
  | cons _ _ ih => exact analytic_at_directional_operator (v _) ih

inductive GermExpressionBound (Γ : Set (E → ℂ)) (p : E) : ℕ → ℕ → (E → ℂ) → Prop
  | gen {g} : g ∈ Γ → GermExpressionBound Γ p 1 1 g
  | zero : GermExpressionBound Γ p 0 0 0
  | add {N N' d F G} : GermExpressionBound Γ p N d F → GermExpressionBound Γ p N' d G → GermExpressionBound Γ p (N + N') d (F + G)
  | mul {N N' d d' F G} : GermExpressionBound Γ p N d F → GermExpressionBound Γ p N' d' G → GermExpressionBound Γ p (N * N') (d + d') (F * G)
  | mono {N N' d d' F G} : GermExpressionBound Γ p N d F → N ≤ N' → d ≤ d' → F =ᶠ[𝓝 p] G → GermExpressionBound Γ p N' d' G
variable {Γ : Set (E → ℂ)} {N d M : ℕ}
theorem GermExpressionBound.ana_103 (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (h : GermExpressionBound Γ p N d F) : AnalyticAt ℂ F p := by
  induction h with
  | gen m => exact a _ m
  | zero => exact analyticAt_const
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | mono _ _ _ e u => exact u.congr e
theorem GermExpressionBound.pow_mul_mem_of_span_mul_le {S : Subring ℂ} (a : ∀ g ∈ Γ, g p ∈ S) (h : GermExpressionBound Γ p N d F) : F p ∈ S := by
  induction h with
  | gen m => exact a _ m
  | zero => exact zero_mem S
  | add _ _ u v => exact add_mem u v
  | mul _ _ u v => exact mul_mem u v
  | mono _ _ _ e u => exact e.eq_of_nhds ▸ u
theorem GermExpressionBound.le {R : ℝ} (r : 1 ≤ R) (a : ∀ g ∈ Γ, ‖σ (g p)‖ ≤ R) (h : GermExpressionBound Γ p N d F) : ‖σ (F p)‖ ≤ N * R ^ d := by
  induction h with
  | gen m => simpa using a _ m
  | zero => simp
  | add _ _ u v => rw [Pi.add_apply, map_add, Nat.cast_add, add_mul]; exact norm_add_le_of_le u v
  | mul _ _ u v =>
    rw [Pi.mul_apply, map_mul, Nat.cast_mul, pow_add, mul_mul_mul_comm]; exact norm_mul_le_of_le u v
  | mono _ i j e u => exact e.eq_of_nhds ▸ u.trans (by gcongr)
theorem GermExpressionBound.exists_monic_division_degree_bound (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (b : ∀ g ∈ Γ, GermExpressionBound Γ p M M (exists_monic_division_degree_bound V x g)) (h : GermExpressionBound Γ p N d F) :
    GermExpressionBound Γ p (N * d * M) (d + M) (exists_monic_division_degree_bound V x F) := by
  induction h with
  | gen m => exact (b _ m).mono (by omega) (by omega) .rfl
  | zero => exact GermExpressionBound.zero.mono zero_le zero_le (constant_division_term_eq_zero 0).symm.eventuallyEq
  | add s t u v => exact (u.add v).mono (le_of_eq (by ring)) le_rfl (eventually_transform_add_1 (s.ana_103 a) (t.ana_103 a)).symm
  | mul s t u v =>
    exact ((s.mul v).add ((t.mul u).mono le_rfl (by omega) .rfl)).mono (le_of_eq (by ring)) (by omega)
      (deriv_mul_eventually (s.ana_103 a) (t.ana_103 a)).symm
  | mono _ i j e u => exact u.mono (by gcongr) (by omega) (germ_congr_of_eventually_eq e)

theorem exists_exponential_summability : valuation_tuple_number_field_condition := by
  rintro E ι _ _ _ V v p F ⟨m, u, i₀, e, h⟩ s
  choose P hP using fun i => (h i).2
  let Γ := fun b : Finset ℂ => Set.range (fun i q => u q i) ∪ Function.const E '' b
  have k : ∀ Q : MvPolynomial (Fin m) ℂ, ∀ᶠ b in atTop, ∀ᶠ N in atTop, GermExpressionBound (Γ b) p N N fun q => MvPolynomial.eval (u q) Q := by
    have l : ∀ {b N d F G}, GermExpressionBound (Γ b) p N d F → F = G → ∀ᶠ N in atTop, GermExpressionBound (Γ b) p N N G := fun h e =>
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun _ c => h.mono c.1 c.2 e.eventuallyEq
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => exact (eventually_ge_atTop {a}).mono fun b c => l (.gen (.inr ⟨a, c (Finset.mem_singleton_self a), rfl⟩))
              (funext fun q => (MvPolynomial.eval_C a).symm)
    | add _ _ i j => exact (i.and j).mono fun b c => (c.1.and c.2).exists.elim fun _ c => l (c.1.add c.2)
                      (funext fun q => (map_add _ _ _).symm)
    | mul_X _ n i => exact i.mono fun b c => c.exists.elim fun _ c => l (c.mul (.gen (.inl ⟨n, rfl⟩)))
                      (funext fun q => by simp)
  obtain ⟨b, evr_100, blm_100⟩ := ((eventually_all.2 fun i => (eventually_all_finset s).2 fun x _ => k (P i x)).and
    (eventually_all.2 fun i => eventually_ge_atTop {u p i})).exists
  obtain ⟨M, hM⟩ := (eventually_all.2 fun i => (eventually_all_finset s).2 (evr_100 i)).exists
  have g : ∀ g ∈ Γ b, AnalyticAt ℂ g p ∧ g p ∈ b ∧ ∀ x ∈ s, GermExpressionBound (Γ b) p M M (exists_monic_division_degree_bound V x g) := by
    rintro _ (⟨i, rfl⟩ | ⟨a, m, rfl⟩)
    · exact ⟨(h i).1, blm_100 i (Finset.mem_singleton_self _), fun x c => (hM i x c).mono le_rfl le_rfl (hP i x).symm⟩
    · exact ⟨analyticAt_const, m, fun x _ => GermExpressionBound.zero.mono zero_le zero_le (constant_division_term_eq_zero a).symm.eventuallyEq⟩
  have j : ∀ w : List ι, (∀ x ∈ w, x ∈ s) → GermExpressionBound (Γ b) p (((M + 1) ^ 2) ^ (w.length + 1) * w.length.factorial)
      ((M + 1) * (w.length + 1)) (tendsto_diagonal_of_uniform V w F) := fun w c => by
    induction w with
    | nil => exact (GermExpressionBound.gen (.inl ⟨i₀, rfl⟩)).mono (Nat.succ_le_of_lt (by positivity)) (by simp) e.symm
    | cons x w ih =>
      refine ((ih fun y m => c y (.tail _ m)).exists_monic_division_degree_bound (fun a m => (g a m).1) fun a m => (g a m).2.2 x (c x (.head _))).mono
        ((Nat.mul_le_mul_left _ M.le_succ).trans_eq ?_) ?_ .rfl
      · rw [List.length_cons, Nat.factorial_succ, Nat.succ_eq_add_one]; ring
      · rw [List.length_cons, mul_add_one _ (w.length + 1)]; omega
  refine ⟨b, fun w c => (j w c).pow_mul_mem_of_span_mul_le fun a m => Subring.subset_closure (g a m).2.1, fun R =>
    ⟨(M + 1) ^ 2 * max R 1 ^ (M + 1), fun σ r w c => ((j w c).le (le_max_right R 1) fun a m =>
      (r _ (g a m).2.1).trans (le_max_left _ _)).trans_eq ?_⟩⟩
  rw [mul_pow, pow_mul]; push_cast; ring

end finite_scale_index.analytic_matrix_data.PrimeToLevelData
