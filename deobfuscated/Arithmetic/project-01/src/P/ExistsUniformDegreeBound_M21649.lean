import P.WittCoordinateLift_M63017
set_option autoImplicit false

namespace HomogeneousFieldForms.CompatibleValuationFamily
open ValuedFieldExtensions_3.CompatibleValuationFamily MvPolynomial
theorem exists_uniform_degree_bound {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] (N d : ℕ) : ∃ M ≤ ((N + 1) * d) ^ d,
    ∀ (δ n : ℕ) (K : Type) [Field K] [NumberField K] (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
    (∀ j, (F j).IsHomogeneous δ) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) → Module.finrank ℚ K = d →
    ∀ (H : (Fin (M + 1) → k) → ℝ) (H' : (Fin (N + 1) → K) → ℝ), (∀ x, 0 ≤ H' x) → (∀ (e : Fin d → K →ₐ[ℚ] k)
      (L : ((Fin d → Fin (N + 1)) → k) → Fin (M + 1) → k), (∀ t, EmbeddingParameters 1 (L · t)) → ∃ C, ∀ x, H (L (exists_ring_model_of_product_independence fun s j => e s (x j))) ≤ (1 : ℕ) * H' x + C) →
    (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | WeightedIrreducibilityBounds H' (exists_ball_eventually_regular F) δ (1 * (n + 1)) x.rep}.encard → Nonempty (HomogeneousCoordinateMap H δ (d + 1) n) := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card (Fin d → Fin (N + 1) × Fin d) = M + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨fun s => (0, s)⟩).ne'
  refine ⟨M, (Nat.le_succ M).trans (hM.ge.trans (by simp)), fun δ n K _ _ F hF nd hd H H' H0 hH hn => ?_⟩
  obtain ⟨e, L, R, hL, hR, repeated_block_matrix, definable_coordinate_bounds⟩ := exists_embedding_tensor_retraction (k := k) K hd (Fintype.equivFinOfCardEq hM)
  have s₀ : Fin d := ⟨0, hd ▸ Module.finrank_pos⟩
  let p : Fin d → Fin (N + 1) → MvPolynomial (Fin (N + 1)) k := fun s j => map (e s : K →+* k) (F j)
  have exists_factorial_unit_bound : ∀ s v, exists_ball_eventually_regular (p s) v = 0 → v = 0 := fun s v h => by
    let := (e s : K →+* k).toAlgebra
    have : IsScalarTower ℚ K k := .of_algebraMap_eq fun a => ((e s).commutes a).symm
    have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) K
    let j : k →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    refine funext fun i => (map_eq_zero j).1 (congrFun (nd (fun i => j (v i)) fun i => ?_) i)
    rw [← comp_aeval_apply, map_eq_zero, aeval_def, ← eval_map]
    exact congrFun h i
  have valuation_bound_polynomial_eval : ∀ s x j, eval (fun j => e s (x j)) (p s j) = e s (exists_ball_eventually_regular F x j) := fun s x j =>
    (map_eval (e s : K →+* k) x (F j)).symm
  have e0 : ∀ s (x : Fin (N + 1) → K), x ≠ 0 → (fun j => e s (x j)) ≠ 0 := fun s x h a => h (funext fun j => (map_eq_zero (e s)).1 (congrFun a j))
  choose G hG hG' using fun J : Fin d → Fin (N + 1) => exists_generators_with_coordinate_ratios (fun s => p s (J s)) fun s => (hF _).map _
  choose g hg hg' using fun t => ((hL t).comp (Φ := fun z J => G J z) hG).comp hR
  let T : (Fin (N + 1) → K) → (Fin d → Fin (N + 1)) → k := fun x => exists_ring_model_of_product_independence fun s j => e s (x j)
  have act : ∀ x, exists_ball_eventually_regular g (L (T x)) = L (T (exists_ball_eventually_regular F x)) := fun x => funext fun t => (hg' t _).trans (by
    simp only [repeated_block_matrix, T, hG', valuation_bound_polynomial_eval]; rfl)
  have iterated_ratio_closure : ∀ (c : k) z, L (c • z) = c • L z := fun c z => funext fun t => ((hL t).smul c z).trans (by rw [pow_one]; rfl)
  have LieStructureConstants : Function.Injective L := Function.LeftInverse.injective repeated_block_matrix
  have h_loc_19327 : L 0 = 0 := by simpa using iterated_ratio_closure 0 0
  have sc : Function.Semiconj (fun x => L (T x)) (exists_ball_eventually_regular F) (exists_ball_eventually_regular g) := fun x => (act x).symm
  obtain ⟨t, ht, first_factor_relation_of_product⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hn)
  have aeval_mem_span_of_quotient_span : t.Finite := Set.finite_of_encard_eq_coe (k := n + 1) first_factor_relation_of_product
  have := aeval_mem_span_of_quotient_span.to_subtype
  have u : t ≃ Fin (n + 1) := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, first_factor_relation_of_product]; rfl)
  refine ⟨⟨g, fun j => by simpa using hg j, (fun x => L (T x)) '' {x | x ≠ 0}, ?_, fun y frame_residual h => ?_,
    fun a => ⟨_, _, (u.symm a).1.rep_nonzero, rfl⟩, fun a => ?_, fun a b c h => ?_⟩⟩
  · rintro _ ⟨x, x0, rfl⟩
    refine ⟨fun a => product_model_ne_zero (e0 · x x0) (LieStructureConstants (a.trans h_loc_19327.symm)), definable_coordinate_bounds x, _, fun a => e0 s₀ x x0 (exists_factorial_unit_bound s₀ _ (funext fun j => ?_)), sc x⟩
    exact (valuation_bound_polynomial_eval _ _ _).trans (by rw [a]; exact map_zero _)
  · by_cases c : y = L (R y)
    · rcases pure_tensor_or_separating_form (z := R y) fun a => frame_residual (by rw [c, a, h_loc_19327]) with ⟨c, v, c0, v0, a⟩ | ⟨φ, a, b, c⟩
      · refine absurd (funext fun J => ?_) (product_model_ne_zero (v := fun s => exists_ball_eventually_regular (p s) (v s)) fun s a => v0 s (exists_factorial_unit_bound _ _ a))
        have : G J (R y) = 0 := congrFun (LieStructureConstants (((funext fun t => (hg' t y).symm).trans h).trans h_loc_19327.symm)) J
        rw [a, (hG J).smul, hG'] at this
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0)
      · obtain ⟨P, a, a'⟩ := a.comp hR
        refine ⟨P, by simpa using a, ?_, by rwa [a']⟩
        rintro _ ⟨x, -, rfl⟩
        simp only [a', repeated_block_matrix, T, b]
    · obtain ⟨t, c⟩ := Function.ne_iff.1 c
      obtain ⟨j, hj⟩ := Function.ne_iff.1 frame_residual
      obtain ⟨P, a, a'⟩ := (EmbeddingParameters.witt_filtration_finset_prod fun _ : Fin d => j).mul ((EmbeddingParameters.co t).fg_adjoin_and_is_transcendence_basis ((hL t).comp hR))
      refine ⟨P, a, ?_, by rw [a']; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hj) (sub_ne_zero.2 c)⟩
      rintro _ ⟨x, -, rfl⟩
      simp only [a', repeated_block_matrix, sub_self, mul_zero]
  · obtain ⟨C, hC⟩ := hH e L hL
    exact WeightedIrreducibilityBounds.map H0 (Z := fun x y => y = L (T x)) (C := C) (by rintro x _ rfl; exact act x) (by rintro x _ rfl; exact hC x) rfl
      (ht (u.symm a).2)
  · refine u.symm.injective (Subtype.ext ?_)
    replace h : T (u.symm a).1.rep = c • T (u.symm b).1.rep := LieStructureConstants (h.trans (iterated_ratio_closure _ _).symm)
    generalize (u.symm a).1 = x, (u.symm b).1 = y at h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact product_model_ne_zero (e0 · _ x.rep_nonzero) (h.trans (zero_smul _ _))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.rep_nonzero
    replace hi : y.rep i ≠ 0 := hi
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep i / y.rep i, funext fun j => ?_⟩
    have a1 : T x.rep _ * _ = T x.rep _ * _ := coordinate_product_update_mul (fun s j => e s (x.rep j)) (fun _ => i) s₀ j
    have a2 : T y.rep _ * _ = T y.rep _ * _ := coordinate_product_update_mul (fun s j => e s (y.rep j)) (fun _ => i) s₀ j
    have a3 : T y.rep (fun _ => i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => (map_ne_zero (e s)).2 hi
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at a1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
    refine (e s₀).injective (mul_left_cancel₀ (mul_ne_zero c0 a3) ?_)
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination e s₀ (y.rep i) * a1 - c * e s₀ (x.rep i) * a2
end HomogeneousFieldForms.CompatibleValuationFamily
