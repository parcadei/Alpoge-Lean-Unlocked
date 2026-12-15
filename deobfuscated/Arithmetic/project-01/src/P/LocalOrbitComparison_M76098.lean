import P.IntegralMatrixHypotheses_M09418
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DeterminantSemiInvariant
open MvPolynomial IntermediateField ValuedFieldExtensions_6 ValuedFieldExtensions_6.lie_subspace_compatible
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

structure AuxiliaryPolynomialBounds (T : Set (k →+* k)) {M : ℕ} (δ n : ℕ) (F : Fin (M + 1) → OrthogonalTripotentDecomposition M k) (Y : Set (Fin (M + 1) → k)) where
  (N r : ℕ)
  I : Ideal (OrthogonalTripotentDecomposition N k)
  G : Fin (N + 1) → OrthogonalTripotentDecomposition N k
  Γ : Ideal (MvPolynomial (Fin (M + 1) ⊕ Fin (N + 1)) k)
  prime : I.IsPrime
  hom : Hom I
  homogeneous_1 : ∀ j, (G j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ G P ∈ I
  nd : ∀ z : Fin (N + 1) → k, I ≤ eval_eq_zero_of_mapped_theta_vanishing k z → cont_diff_at_complex_linear_apply G z = 0 → z = 0
  dim : Algebra.trdeg k (OrthogonalTripotentDecomposition N k ⧸ I) = n
  lin : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0
  tendsto_of_completion_fixed : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (N + 1) → L), eval_eq_zero_of_mapped_theta_vanishing k x = I → ∀ a ∈ adjoin k (Set.range x),
    (∀ O : ValuationSubring L, Over k O → O.valuation a ≤ sup_coordinate_valuation O x) → a ∈ Submodule.span k (Set.range x)
  step : ∀ (v : Fin (M + 1) → k) z, Γ ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim v z) → Γ ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (cont_diff_at_complex_linear_apply F v) (cont_diff_at_complex_linear_apply G z))
  scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → Γ ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim v z) → Γ ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (c • v) (c ^ r • z))
  fin : ∀ v : Fin (M + 1) → k, {z | Γ ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim v z)}.Finite
  dense : ∀ P ∉ I, ∃ p ∈ Y, ∃ z, Γ ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim p z) ∧ I ≤ eval_eq_zero_of_mapped_theta_vanishing k z ∧ (∀ τ ∈ T, ∀ j, τ (z j) = z j) ∧ aeval z P ≠ 0
  twist : ∀ τ ∈ T, ∀ j l, MvPolynomial.map τ (G j) * G l - MvPolynomial.map τ (G l) * G j ∈ I

theorem local_orbit_comparison [IsAlgClosed k] [CharZero k] (T : Set (k →+* k)) {M δ n : ℕ} {F : Fin (M + 1) → OrthogonalTripotentDecomposition M k} {Y : Set (Fin (M + 1) → k)}
    {x : Fin (M + 1) → L} (hδ : δ ≠ 0) (h : Top k x) (hh : Hom (eval_eq_zero_of_mapped_theta_vanishing k x)) {l : Fin (M + 1)} (hl : x l ≠ 0)
    (hF : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ eval_eq_zero_of_mapped_theta_vanishing k x, bind₁ F P ∈ eval_eq_zero_of_mapped_theta_vanishing k x)
    (nd : ∀ v : Fin (M + 1) → k, eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k v → cont_diff_at_complex_linear_apply F v = 0 → v = 0) (dim : Algebra.trdeg k (OrthogonalTripotentDecomposition M k ⧸ eval_eq_zero_of_mapped_theta_vanishing k x) = n)
    (hY : ∀ p ∈ Y, eval_eq_zero_of_mapped_theta_vanishing k x ≤ eval_eq_zero_of_mapped_theta_vanishing k p) (hd : ∀ G ∉ eval_eq_zero_of_mapped_theta_vanishing k x, ∃ p ∈ Y, aeval p G ≠ 0)
    (hT : ∀ p ∈ Y, ∀ τ ∈ T, (∀ i, τ (p i) = p i) ∧ ∃ c : k, c ≠ 0 ∧ ∀ i, τ (c * cont_diff_at_complex_linear_apply F p i) = c * cont_diff_at_complex_linear_apply F p i) :
    Nonempty (AuxiliaryPolynomialBounds T δ n F Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hδ
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  obtain ⟨φ, hφ⟩ := h.exists_alg_hom_of_equal_relations (y := cont_diff_at_complex_linear_apply F x) (coordinate_polynomial_base_change (fun i => IsIntegral.of_pow m.succ_pos (integral_of_mem_bounded_family (coordinate_pow_mem_of_homogeneous_system hh hx hF nd i)))
    (fun P hP => (aeval_bind₁ x F P).symm.trans (maps P hP)) dim)
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite k (B k x (r + 1)) := Module.Finite.iff_fg.2 (hr _).1
  obtain ⟨N, β, q, hq⟩ := h.valuation_comparison_of_linear_forms hY hd (B k x (r + 1))
  haveI : Nontrivial (B k x (r + 1)) := ⟨⟨⟨_, pow_mem_graded_space l _⟩, 0, fun e => pow_ne_zero _ hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, weighted_idempotent_presentation⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hw : ∀ j, w j ∈ B k x (r + 1) := fun j => weighted_idempotent_presentation ▸ (β j).2
  have sp : B k x (r + 1) ≤ Submodule.span k (Set.range w) := by
    rw [weighted_idempotent_presentation, show (Set.range fun j => (β j : L)) = (B k x (r + 1)).subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent k w := weighted_idempotent_presentation ▸ β.linearIndependent.map' (B k x (r + 1)).subtype (Submodule.ker_subtype _)
  choose G hG h_loc_16674 using fun j => filtered_piece_le_homogeneous_image (fun j hj => (hr j).2 (Nat.le_of_succ_le hj)) sp m (mul_comm (m + 1) (r + 1) ▸
    generated_filtration_le_mul (w := fun i => φ.toRingHom (x i)) (fun i O hO => by
      rw [show φ.toRingHom (x i) = _ from hφ i]; exact valuation_homogeneous_eval_le O hO x (hF i))
      (map_mem_bounded_family_1 φ.toRingHom (fun c => ⟨c, φ.commutes c⟩) hx (hw j)))
  replace h_loc_16674 : ∀ j, φ (w j) = cont_diff_at_complex_linear_apply G w j := fun j => (h_loc_16674 j).symm
  have hs : ∀ c : k, c ≠ 0 → ∃ s : L →ₐ[k] L, (∀ i, s (x i) = algebraMap k L c * x i) ∧
      ∀ j, s (w j) = algebraMap k L (c ^ (r + 1)) * w j := fun c hc => by
    obtain ⟨s, hs⟩ := h.eval_weighted_homogeneous_scale hh hc
    exact ⟨s, hs, fun j => by rw [map_pow]; exact h.map_homogeneous_eq_pow_mul hh hl s ((map_ne_zero _).2 hc) hs (hw j)⟩
  have ist_101 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range w)) (x i) := fun i =>
    IsIntegral.of_pow r.succ_pos (is_integral_of_mem_subalgebra_1 (Algebra.span_le_adjoin k _ (sp (pow_mem_graded_space i _))))
  have step : ∀ (v : Fin (M + 1) → k) z, eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim v z) →
      eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (cont_diff_at_complex_linear_apply F v) (cont_diff_at_complex_linear_apply G z)) := fun v z wed_100 => by
    convert annihilator_le_of_evaluation wed_100 φ (Sum.elim (fun i => rename Sum.inl (F i)) fun j => rename Sum.inr (G j)) (by
      rintro (i | j) <;> simp [aeval_rename, cont_diff_at_complex_linear_apply, hφ, h_loc_16674]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, cont_diff_at_complex_linear_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim v z) →
      eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim x w) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (c • v) (c ^ (r + 1) • z)) := fun v z c hc wed_100 => by
    obtain ⟨s, s1, s2⟩ := hs c hc
    convert annihilator_le_of_evaluation wed_100 s (Sum.elim (fun i => C c * X (.inl i)) fun j => C (c ^ (r + 1)) * X (.inr j)) (by
      rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := exists_nearby_value_with_bounded_finset fun j => integral_of_mem_bounded_family (hw j)
  have hψ : ∀ τ ∈ T, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) ∧ ∀ j, ψ (w j) = w j := fun τ hτ => by
    have e : ∀ p ∈ Y, ∀ P, aeval p (MvPolynomial.map τ P) = 0 ↔ aeval p P = 0 := fun p hp P => by
      rw [← map_aeval_eq_aeval_map_of_compatible τ τ (fun _ => rfl) (hT p hp τ hτ).1, map_eq_zero]
    obtain ⟨ψ, hψ⟩ := h.lift ((aeval x : OrthogonalTripotentDecomposition M k →ₐ[k] L).toRingHom.comp (MvPolynomial.map τ)) fun P =>
      ⟨fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd P b; exact c ((e p hp P).1 (hY p hp a)),
        fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd _ b; exact c ((e p hp P).2 (hY p hp a))⟩
    refine ⟨ψ, hψ, fun j => ?_⟩
    have a1 : (fun i => ψ (x i)) = x := funext fun i => by simpa using hψ (X i)
    have a2 : ψ (w j) ∈ B k x (r + 1) := by
      have := map_mem_bounded_family_1 ψ (fun c => ⟨τ c, by simpa using hψ (C c)⟩) hx (hw j)
      rwa [a1] at this
    subst weighted_idempotent_presentation
    refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2⟩) (y := β j) fun i => ?_)
    refine (integral_matrix_fiber_unique (hY _ (hq i).1) ((hq i).2 ⟨_, a2⟩) (eval_frobenius_scaling τ ψ hψ (hT _ (hq i).1 τ hτ).1 ((hq i).2 (β j)))).trans ?_
    rw [β.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨⟨N, r + 1, eval_eq_zero_of_mapped_theta_vanishing k w, G, eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim x w), RingHom.ker_isPrime _, fun P hP j => aeval_homogeneous_component_eq_zero_2 (fun c hc => ?_) j, hG,
    fun P hP => ?_, fun z hz h0 => ?_, (le_antisymm (quotient_trdeg_le fun j => integral_of_mem_bounded_family (hw j)) (quotient_trdeg_le ist_101)).trans dim, fun P hP h1 => ?_,
    fun L' _ _ y hy a ha hO => ?_, step, scale, fin, fun P hP => ?_, fun τ hτ j j' => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    obtain ⟨s, -, h⟩ := hs c fun h => hc (by simp [h])
    rw [← funext h, ← comp_aeval_apply, show aeval w P = 0 from hP, map_zero]
  · rw [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_bind₁, show (fun i => aeval w (G i)) = fun i => φ (w i) from (funext h_loc_16674).symm, ← comp_aeval_apply,
      mem_vanishing_ideal_iff_aeval_eq_zero.1 hP, map_zero]
  · obtain ⟨u, u1, rfl⟩ := exists_extension_preserving_relations (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [ist_101 i, is_integral_of_mem_subalgebra_1 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (u1 (x := rename Sum.inl P) (mem_vanishing_ideal_iff_aeval_eq_zero.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (pow_mem_graded_space i _))
        have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i) ^ (r + 1)) (mem_vanishing_ideal_iff_aeval_eq_zero.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : k)).infinite_compl.image (smul_left_injective k a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    have := scale _ _ c (fun h => hc (by simp [h])) u1
    rwa [a2, smul_zero] at this
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [mem_vanishing_ideal_iff_aeval_eq_zero] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (adjoin_eq_top_of_tower (k := k) (x := y)).exists_alg_hom_of_equal_relations (y := w) (hy.symm.trans annihilator_up.symm)
    have a0 : up k y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have a1 := map_mem_bounded_family_1 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) a0 (mem_of_alg_hom_mem (adjoin k (Set.range y)).val a0
      (s := ⟨a, ha⟩) (j := 1) fun O h => by rw [pow_one]; exact hO O h)
    rw [show (fun i => ρ.toRingHom (up k y i)) = w from funext hρ] at a1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (mul_one (r + 1) ▸ generated_filtration_le_mul hw a1))
    have a2 : ∑ j, c j • up k y j = ⟨a, ha⟩ := ρ.toRingHom.injective (by
      rw [← hc]; show ρ _ = _; simp [hρ])
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have := congrArg (adjoin k (Set.range y)).val a2
    simp only [map_sum, map_smul] at this
    exact this
  · obtain ⟨p, hp, z, a1, a2⟩ := h.exists_nonzero_fiber hY hd w (b := aeval w P) hP
    refine ⟨p, hp, z, aeval_ne_zero_of_eval_ne_zero (hY p hp) (by rintro (i | j); exacts [mixed_monomial_mul_vec i, a1 j]), aeval_ne_zero_of_eval_ne_zero (hY p hp) a1, fun τ hτ j => ?_,
      a2 _ (valuation_aeval_le_one_and_ev a1 P)⟩
    obtain ⟨ψ, evr_100, blm_100⟩ := hψ τ hτ
    exact integral_matrix_fiber_unique (hY p hp) (blm_100 j ▸ eval_frobenius_scaling τ ψ evr_100 (hT p hp τ hτ).1 (a1 j)) (a1 j)
  · obtain ⟨ψ, evr_100, blm_100⟩ := hψ τ hτ
    have def_100 : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c) := fun c => by simpa using evr_100 (C c)
    have par_102 : ∀ i, ψ (x i) = x i := fun i => by simpa using evr_100 (X i)
    have auxiliary_height_bound : ψ (φ (w j / w j')) = φ (ψ (w j / w j')) := app_eq_of_eq_on_unit (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
      (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, def_100, φ.commutes]) (fun i i' => by
        show ψ (φ _) = φ (ψ _)
        by_cases h0 : x i' = 0
        · simp [h0]
        have c1 := (map_ne_zero φ).2 h0
        have c2 : MvPolynomial.map τ (F i) * F i' - MvPolynomial.map τ (F i') * F i ∈ eval_eq_zero_of_mapped_theta_vanishing k x := by_contra fun e => by
          obtain ⟨p, hp, d⟩ := hd _ e
          obtain ⟨d1, c, d2, d3⟩ := hT p hp τ hτ
          refine d (mul_left_cancel₀ ((map_ne_zero τ).2 d2) ?_)
          have analytic_complexity_bound := d3 i
          have valuation_bound_of_zero_free_polydisc := d3 i'
          simp only [map_sub, map_mul, ← map_aeval_eq_aeval_map_of_compatible τ τ (fun _ => rfl) d1, cont_diff_at_complex_linear_apply] at analytic_complexity_bound valuation_bound_of_zero_free_polydisc ⊢
          linear_combination aeval p (F i') * analytic_complexity_bound - aeval p (F i) * valuation_bound_of_zero_free_polydisc
        rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_sub, map_mul, map_mul, ← evr_100, ← evr_100, sub_eq_zero] at c2
        rw [map_div₀, map_div₀, map_div₀, par_102, par_102, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, hφ, hφ]
        exact c2.trans (mul_comm _ _)) _ (h.div_mem_ratio_adjoin hh hl (hw j) (hw j'))
    have c1 := (map_ne_zero φ).2 (li.ne_zero j')
    rw [map_div₀, map_div₀, map_div₀, blm_100, blm_100, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, h_loc_16674, h_loc_16674] at auxiliary_height_bound
    rw [mem_vanishing_ideal_iff_aeval_eq_zero, map_sub, map_mul, map_mul, ← map_aeval_eq_aeval_map_of_compatible τ ψ def_100 blm_100, ← map_aeval_eq_aeval_map_of_compatible τ ψ def_100 blm_100, sub_eq_zero]
    exact auxiliary_height_bound.trans (mul_comm _ _)

end
end ValuedFieldExtensions_3.DeterminantSemiInvariant
