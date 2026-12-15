import P.ExistsNearbyValueWithBoundedFinset_M12584

namespace NumberFieldPolynomials_6

open NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

variable {ι σ K L : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field L] {d n : ℕ} {f : σ → ι}

private theorem eval_smul_of_homogeneous {G : MvPolynomial ι K} (hG : G.IsHomogeneous n) (κ : K) (x : ι → K) :
    eval (κ • x) G = κ ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hα]
  ring

private theorem pderiv_local_presentation_eq_zero {b l : ι} (hl : l ≠ b) (hf : l ∉ range f) (c : (Fin d → Option σ) → L) :
    pderiv l (exists_local_hypersurface_presentation f b c) = 0 := by
  have h : exists_local_hypersurface_presentation f b c = rename (fun o : Option σ => o.elim b f) (∑ m, C (c m) * ∏ j, X (m j)) := by
    simp [exists_local_hypersurface_presentation]
  refine pderiv_eq_zero_of_notMem_vars fun wed_100 => ?_
  rw [h] at wed_100
  obtain ⟨_ | s, -, ho⟩ := mem_vars_rename _ _ wed_100
  exacts [hl ho.symm, hf ⟨s, ho⟩]

theorem projective_chart_condition (hn : d + 1 ≤ n) (b : ι) : projective_point_field_condition Sum.isLeft n (exists_universal_chart_overlap d f b) := by
  classical
  refine ⟨⟨Pi.single true 1 + ∑ _j : Fin d, Pi.single false 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
    (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun j _ =>
      isWeightedHomogeneous_X ℤ _ _)⟩, ?_, fun α => ?_⟩
  · have h : (exists_universal_chart_overlap d f b).IsHomogeneous (1 + ∑ _j : Fin d, 1) :=
      IsHomogeneous.sum _ _ _ fun m _ =>
        (isHomogeneous_X ℤ _).mul (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X ℤ _)
    refine h.totalDegree_le.trans ?_
    simpa [add_comm] using hn
  · let e : (Fin d → Option σ) → (ι × (Fin d → Option σ)) ⊕ ι →₀ ℕ := fun m =>
      Finsupp.single (.inl (b, m)) 1 + ∑ j, Finsupp.single (.inr ((m j).elim b f)) 1
    have he : Injective e := fun m m' h => by
      by_contra hm
      simpa [e, hm, Finsupp.finsetSum_apply] using DFunLike.congr_fun h (.inl (b, m'))
    have h : exists_universal_chart_overlap d f b = ∑ m, monomial (e m) 1 := Finset.sum_congr rfl fun m _ => by
      simp only [e, X, ← monomial_sum_one, monomial_mul_monomial, mul_one]
    have h1 : (Finset.univ.filter fun m => e m = α).card ≤ 1 := Finset.card_le_one.2 fun m hm m' hm' =>
      he ((Finset.mem_filter.1 hm).2.trans (Finset.mem_filter.1 hm').2.symm)
    rw [h, coeff_sum]
    simp only [coeff_monomial, Finset.sum_boole, Int.natAbs_natCast]
    omega

theorem chart_eval_eq_local_presentation (ρ : ι → (Fin d → Option σ) → L) (b : ι) :
    exists_nearby_value_with_bounded_finset (fun s : ι × _ => ρ s.1 s.2) (exists_universal_chart_overlap d f b) = exists_local_hypersurface_presentation f b (ρ b) := by
  simp [exists_nearby_value_with_bounded_finset, exists_universal_chart_overlap, exists_local_hypersurface_presentation]

theorem local_polynomial_homogeneous (b : ι) (c : (Fin d → Option σ) → L) : (exists_local_hypersurface_presentation f b c).IsHomogeneous d := by
  have h : (exists_local_hypersurface_presentation f b c).IsHomogeneous (∑ _j : Fin d, 1) :=
    IsHomogeneous.sum _ _ _ fun m _ => (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X L _).C_mul _
  simpa using h

theorem map_hypersurface_presentation (i : L →+* K) (b : ι) (c : (Fin d → Option σ) → L) :
    map i (exists_local_hypersurface_presentation f b c) = exists_local_hypersurface_presentation f b fun m => i (c m) := by
  simp [exists_local_hypersurface_presentation]

theorem nonsingular_local_coordinates [Fintype ι] {ρ : ι → (Fin d → Option σ) → L} {x : ι → L}
    (h : ∀ b ∉ range f, eval x (exists_local_hypersurface_presentation f b (ρ b)) = 0 ∧ eval x (pderiv b (exists_local_hypersurface_presentation f b (ρ b))) ≠ 0) :
    Isn_100 f (fun b => exists_local_hypersurface_presentation f b (ρ b)) x := by
  refine ⟨fun l hl => (h l hl).1, fun w hw hs => funext fun b => ?_⟩
  by_cases hb : b ∈ range f
  · obtain ⟨s, rfl⟩ := hb
    exact hw s
  · have h1 := hs b hb
    rw [finsum_over_fiber_eq_base_add_ite, Finset.sum_eq_single b (fun l _ hl => ?_) (by simp)] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (h b hb).2
    · by_cases hl' : l ∈ range f
      · obtain ⟨s, rfl⟩ := hl'
        rw [hw, zero_mul]
      · rw [pderiv_local_presentation_eq_zero hl hl', map_zero, mul_zero]

theorem hypersurface_derivative_relation [Fintype ι] (i : L →+* K) {ρ : ι → (Fin d → Option σ) → L} {x : ι → L} {κ : K}
    (hκ : κ ≠ 0) (h : ∀ b ∉ range f, eval x (exists_local_hypersurface_presentation f b (ρ b)) = 0 ∧ eval x (pderiv b (exists_local_hypersurface_presentation f b (ρ b))) ≠ 0)
    {v : σ → ι → L} (wed_100 : Dua_100 f (fun b => exists_local_hypersurface_presentation f b (ρ b)) x v) (T : Matrix ι σ K)
    (hT : ∀ b ∉ range f, ∀ j, ∑ l, eval (κ • (i ∘ x)) (pderiv l (exists_local_hypersurface_presentation f b fun m => i (ρ b m))) * T l j = 0) :
    (fun I : σ → ι => (T.submatrix I id).det) = (T.submatrix f id).det • (i ∘ min_115 v) := by
  have key : ∀ {G : MvPolynomial ι L} {k : ℕ}, G.IsHomogeneous k →
      eval (κ • (i ∘ x)) (map i G) = κ ^ k * i (eval x G) := fun {G k} hG => by
    rw [eval_smul_of_homogeneous (hG.map i), eval_map, eval₂_comp]
  have hd : ∀ b l, eval (κ • (i ∘ x)) (pderiv l (exists_local_hypersurface_presentation f b fun m => i (ρ b m))) =
      κ ^ (d - 1) * i (eval x (pderiv l (exists_local_hypersurface_presentation f b (ρ b)))) := fun b l => by
    rw [← map_hypersurface_presentation, pderiv_map, key (local_polynomial_homogeneous b (ρ b)).pderiv]
  have hs : Isn_100 f (fun b => exists_local_hypersurface_presentation f b fun m => i (ρ b m)) (κ • (i ∘ x)) :=
    nonsingular_local_coordinates (ρ := fun b m => i (ρ b m)) fun b hb => ⟨by
      rw [← map_hypersurface_presentation, key (local_polynomial_homogeneous b (ρ b)), (h b hb).1, map_zero, mul_zero], by
      rw [hd]
      exact mul_ne_zero (pow_ne_zero _ hκ) ((map_ne_zero i).2 (h b hb).2)⟩
  have hT' : ∀ j l, T l j = ∑ s, T (f s) j * i (v s l) := fun j l => by
    refine sub_eq_zero.1 (congrFun (hs.unique (fun l => T l j - ∑ s, T (f s) j * i (v s l))
      (fun t => ?_) fun b hb => ?_) l)
    · simp [wed_100.dual, apply_ite i]
    · have h1 : ∀ s, ∑ l, i (v s l) * i (eval x (pderiv l (exists_local_hypersurface_presentation f b (ρ b)))) = 0 := fun s => by
        simpa [finsum_over_fiber_eq_base_add_ite] using congrArg i (wed_100.tangent s b hb)
      have h2 := hT b hb j
      simp only [finsum_over_fiber_eq_base_add_ite, aeval_eq_eval, hd] at h2 ⊢
      calc _ = ∑ l, κ ^ (d - 1) * i (eval x (pderiv l (exists_local_hypersurface_presentation f b (ρ b)))) * T l j -
            ∑ s, T (f s) j * κ ^ (d - 1) * ∑ l, i (v s l) * i (eval x (pderiv l (exists_local_hypersurface_presentation f b (ρ b)))) := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by simp [h1, h2]
  funext I
  have h3 : T.submatrix I id = (i.mapMatrix (Matrix.of fun s t => v s (I t))).transpose * T.submatrix f id := by
    ext a j
    rw [Matrix.submatrix_apply, id, hT', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [h3, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, mul_comm]
  rfl

end NumberFieldPolynomials_6
