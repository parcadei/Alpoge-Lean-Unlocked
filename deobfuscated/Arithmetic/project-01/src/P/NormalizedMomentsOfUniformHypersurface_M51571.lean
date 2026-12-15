import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsUniformValuationBoundOfIsAlgebra_M27285
set_option autoImplicit false
namespace ProjectiveVarieties_1.K
theorem normalized_moments_of_uniform_hypersurfaces : UniformHypersurfaceHypotheses → NormalizedMomentBounds := by
  intro o k E _ _ _ _ n z D μ X _ _ r l η c ε x h
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  refine ⟨⌈2 * X.height_1 x / ε⌉₊, fun N J _ a b hab h0 => ?_⟩
  suffices s : ∀ m, ∀ w : List (Fin r), w.length = m → exists_glued_residue_data η a b w = 0 from fun w => s _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hw
  by_contra ne
  have T := o.tensor E _ (Fin r) X.A c h.matrix_condition_2 Unit (fun _ => ()) (fun _ => -ε) m (fun _ => ())
    (fun I => exists_glued_residue_data η a b (List.ofFn I)) (fun _ _ _ e => (e rfl).elim) (fun _ s S p _ => h.slope s S p fun _ q => (q trivial).elim)
    (fun e => ne (by
      subst hw
      have := congrFun e w.get
      rwa [List.ofFn_get] at this)) fun _ _ => rfl
  have hk : ∀ p (d : k), X.A.v p (algebraMap E _ (algebraMap k E d)) ≤ 1 := fun p d => by
    obtain ⟨u, i, _, _, q, -⟩ := (X.germ p).frame
    have := ((X.germ p).val (algebraMap k E d) 1).2 (by
      rcases eq_or_ne d 0 with rfl | d0
      · simp
      · have := q.2.2 (MvPolynomial.C d) (by simpa using d0) (by simp)
        rw [MvPolynomial.aeval_C] at this
        rw [this, map_one])
    simpa using this
  have le := fun p i => le_ciSup (f := fun i => X.A.v p (algebraMap E _ (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x i))) (Set.finite_range _).bddAbove i
  have h1 : ∀ p, 1 ≤ ⨆ i, X.A.v p (algebraMap E _ (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x i)) := fun p => by simpa [SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer] using le p 0
  have ex := fun p => exists_eq_ciSup_of_finite (f := fun i => X.A.v p (algebraMap E _ (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x i)))
  have B := divisor_count_cube_bound_1.exists_local_analytic_test (fun p => ⨆ I, X.A.v p (arithmeticAction_1 (c p) (X.A.e p ∘ fun I : Fin m → Fin r => exists_glued_residue_data η a b (List.ofFn I)) I)) _ N
    (fun p => Real.iSup_nonneg fun I => (X.A.v p).nonneg _) h1 (fun p => Real.iSup_le (fun I => by
      rw [X.emb]
      exact divisor_count_cube_bound_1.stable_field_bound (X.A.nonarchimedean_sum_le_one_mul p) (X.F p) (X.ξ p) (X.germ p).sub (X.germ p).keep η (c p) (h.matrix_condition_2.1 p) (h.lattice p) (hk p) _ (h1 p) a b hab
        m (fun w q => ih _ q w rfl) I) (sq_nonneg _))
    ((Set.finite_iUnion fun i => X.A.fin (SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer x i)).subset fun p q => by
      obtain ⟨i, e⟩ := ex p
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      show 1 < X.A.v p (X.A.e p _)
      rw [X.emb]
      exact lt_of_lt_of_eq q e.symm)
  refine divisor_count_cube_bound_1.exists_exponential_counting_parameters (H := X.height_1 x) (N := N) (m := m) h.pos (not_le.1 fun q => ne (h0 w (hw ▸ q))) ?_
  simp only [base_change_of_transcendence_basis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at T
  unfold LocalGermData.height_1
  linarith
end ProjectiveVarieties_1.K
