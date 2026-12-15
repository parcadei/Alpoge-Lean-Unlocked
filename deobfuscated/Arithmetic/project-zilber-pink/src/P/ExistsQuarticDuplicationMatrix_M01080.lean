import P.ExistsComplexLatticeRealization_M01044

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix Ideal.Quotient
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p m : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : ScaledLaurentMonomialData n m R}

theorem fix' {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A) (o : ι → A) (h0 : ∀ i, T o i - o i ∈ I)
    (h : ∀ k v v', (∀ i, v i - o i ∈ I) → (∀ i, v' i - o i ∈ I) → (∀ i, v i - v' i ∈ I ^ (k + 1)) →
      ∀ i, T v i - T v' i ∈ I ^ (k + 2)) : ∃! v, (∀ i, v i - o i ∈ I) ∧ T v = v := by
  classical
  have mul_vec_mem_valuation_ring : ∀ i, o i - o i ∈ I := fun i => by simp
  have s : ∀ v, (∀ i, v i - o i ∈ I) → ∀ i, T v i - o i ∈ I := fun v e i => by
    simpa using add_mem (Ideal.pow_le_self two_ne_zero (h 0 v o e mul_vec_mem_valuation_ring (by simpa using e) i)) (h0 i)
  have s' : ∀ v i, T (if ∀ i, v i - o i ∈ I then v else o) i - o i ∈ I := fun v => s _ (by split_ifs <;> assumption)
  obtain ⟨v, e, u⟩ := exists_base_coordinates_of_galois_stable_line I (fun v => T (if ∀ i, v i - o i ∈ I then v else o)) fun k v v' e i => by
    cases k with
    | zero => simpa using sub_mem (s' v i) (s' v' i)
    | succ k =>
      have q : (∀ i, v i - o i ∈ I) ↔ ∀ i, v' i - o i ∈ I := forall_congr' fun i => by
        rw [← sub_add_sub_cancel (v i) (v' i), I.add_mem_iff_right (Ideal.pow_le_self k.succ_ne_zero (e i))]
      by_cases c : ∀ i, v i - o i ∈ I
      · rw [ite_eq_left c, ite_eq_left (q.1 c)]; exact h k v v' c (q.1 c) e i
      · rw [ite_eq_right c, ite_eq_right (mt q.2 c)]; simp
  have m : ∀ i, v i - o i ∈ I := e ▸ s' v
  exact ⟨v, ⟨m, (congrArg T (ite_eq_left m)).symm.trans e⟩, fun w q => u w ((congrArg T (ite_eq_left q.1)).trans q.2)⟩
theorem hom_ext_of_nilpotent_bounds (o : a.AffineRelationSystem p H μ Λ) (P : comm_ring_condition p A) {N : Ideal A} (nil : IsNilpotent N) {x x' : R →+* A}
    (h : dist_le_of_observable_family_close (Ideal.span {(p : A)} ⊔ N) x x') (e : ∀ i, x' (a.t i) = x (a.t i)) : x' = x := RingHom.ext fun f => by
  have := P.2
  refine sub_eq_zero.1 (finite_scale_index.SelfAdjointLieProjection.eq_zero_of_mem_all_ideal_powers (I := Ideal.span {(p : A)}) fun k => ?_)
  have := finite_scale_index.SelfAdjointLieProjection.adic_complete_of_nilpotent (I := (Ideal.span {(p : A)} ⊔ N).map (mk (Ideal.span {(p : A)} ^ k))) (by
    rw [Ideal.map_sup]
    exact (Commute.all _ _).isNilpotent_add ⟨k, (Ideal.map_pow _ _ _).symm.trans (Ideal.map_quotient_self _)⟩
      (nil.imp fun j e => (Ideal.map_pow _ _ _).symm.trans ((congrArg _ e).trans Ideal.map_bot)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (finite_scale_index.SelfAdjointLieProjection.SplitInvariantFrame.ext o.exists_unique_adic_variable_lift (x := (mk _).comp x) (x' := (mk _).comp x')
    (Ideal.mem_map_of_mem (mk (Ideal.span {(p : A)} ^ k)) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (p : A))))
    (fun f => Ideal.mem_map_of_mem (mk (Ideal.span {(p : A)} ^ k)) (h f)) fun i => congrArg _ (e i)) f)

theorem addition_formula_derivatives {I : Ideal B} (a a' : B) (ε y s : Fin m → B) (h : a - (a' - -∑ i, ε i * y i) + ∑ i, ε i * (y i - -s i) ∈ I) :
    ∑ i, ε i * s i + (a - a') ∈ I := by
  convert h using 1
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring
theorem exists_quartic_duplication_matrix (o : a.AffineRelationSystem p H μ Λ) (fb : exists_unique_controlled_fiber_map_of_lift p H μ Λ a) (E : PairedRepresentationBounds H μ B) (J : Ideal B) [IsAdicComplete J B]
    (c : IsAdicComplete (Ideal.span {(p : B)} ⊔ J) B) (P : comm_ring_condition p B) (Q : ∀ r, comm_ring_condition p (B ⧸ J ^ r)) {φ : B →+* B} (L' : Lift p φ)
    (j : ∀ r, J ^ (r + 1) ≤ (J ^ (r + 2)).comap φ) {G k₀ : transform_compatible n B} (w : differential_family_bound p H μ Λ G) {z₀ : R →+* B} (shifted_commutator_sandwich_eq_zero : valuation_transform_condition H Λ k₀)
    (mul_106 : RingBifiltration H μ k₀) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ G₁, ControlledFiberMap p H a φ z₀ G₁ → (G * k₀).map (mk (J ^ 1)) = (k₀.map φ * G₁).map (mk (J ^ 1))) :
    ∃! s : (R →+* B) × transform_compatible n B, Inv_100 p H μ Λ a φ G s.1 s.2 ∧ dist_le_of_observable_family_close J z₀ s.1 ∧ growth_subalgebra.coordinate_integrality_condition_1 J s.2 k₀ := by
  obtain ⟨g, g1, rfl⟩ := w
  obtain ⟨e, translated_coordinate_estimate⟩ := o.translated_coordinate_estimate
  have differential_lie_comparison_reindex := Ideal.mem_sup_left (T := J) (Ideal.mem_span_singleton_self (p : B))
  have h1 : ∀ τ : Fin m → B, ∃ z : R →+* B, (∀ i, τ i - z₀ (a.t i) ∈ J) → dist_le_of_observable_family_close (Ideal.span {(p : B)} ⊔ J) z₀ z ∧ ∀ i, z (a.t i) = τ i :=
    fun τ => (em _).elim (fun h : ∀ i, τ i - z₀ (a.t i) ∈ J => (o.exists_unique_adic_variable_lift B _ c differential_lie_comparison_reindex z₀ τ fun i => Ideal.mem_sup_right (h i)).exists.imp
      fun _ q _ => q) fun h => ⟨z₀, fun q => (h q).elim⟩
  choose z hz using h1
  choose G₁ hG h_mem_1032 using fun x => (fb B φ x P L').1
  choose g₁ a₁ e₁ using fun x => ((fb B φ x P L').2 _ (hG x)).1
  have adjoint_conjugate_bracket_coordinates : z (z₀ ∘ a.t) = z₀ := (o.exists_unique_adic_variable_lift B _ c differential_lie_comparison_reindex z₀ _ fun i => by simp).unique (hz _ fun i => by simp) ⟨fun f => by simp, fun _ => rfl⟩
  have dyadic_quadratic_valuation_bound : ∀ r τ τ', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ r) →
      ∀ f, z τ f - z τ' f ∈ J ^ r := fun r τ τ' h h' e f => Ideal.Quotient.eq.1 (DFunLike.congr_fun (hom_ext_of_nilpotent_bounds o (Q r)
    (N := J.map (mk (J ^ r))) ⟨r, (Ideal.map_pow _ _ _).symm.trans (Ideal.map_quotient_self _)⟩ (x := (mk _).comp (z τ'))
    (x' := (mk _).comp (z τ)) (fun f => by
      have := Ideal.mem_map_of_mem (mk (J ^ r)) (sub_mem ((hz τ h).1 f) ((hz τ' h').1 f))
      rwa [sub_sub_sub_cancel_right, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at this)
    fun i => Ideal.Quotient.eq.2 (by rw [(hz τ h).2, (hz τ' h').2]; exact e i)) f)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ r, B ⧸ J ^ (r + 1) →+* B ⧸ J ^ (r + 2), ∀ r b, ψ r (mk _ b) = mk _ (φ b) :=
    ⟨fun r => Ideal.quotientMap _ φ (j r), fun _ _ => rfl⟩
  have vr : ∀ r τ τ', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ (r + 1)) →
      (g₁ (z τ)).map (mk (J ^ (r + 2))) = (g₁ (z τ') - g₁ (z τ') * ad H.L B (∑ j, (τ j - τ' j) • fun c => z τ' (a.A j c))).map
        (mk (J ^ (r + 2))) := fun r τ τ' h h' e => by
    have le := Ideal.pow_le_pow_right (I := J) (r + 1).le_succ
    have b := fun x => map_eval_specialization (hG x) (mk (J ^ (r + 2))) (ψ := (ψ r).comp (factor le)) (RingHom.ext (hψ r))
    have := exists_complex_lattice_realization o fb (Q _) (fun u => by
      obtain ⟨u, rfl⟩ := mk_surjective u
      exact (congrArg (· - _) (hψ r u)).symm ▸ pow_le_restrict_scalars (mk _) (L' u)) (fun f f' => eq_zero_iff_mem.2 (Ideal.pow_le_pow_right
        (show r + 2 ≤ r + 1 + (r + 1) by omega) ((pow_add J _ _).ge (Ideal.mul_mem_mul (dyadic_quadratic_valuation_bound _ τ τ' h h' e f) (dyadic_quadratic_valuation_bound _ τ τ' h h' e f'))))) (fun i => (hψ r _).trans
          (eq_zero_iff_mem.2 (j r (dyadic_quadratic_valuation_bound _ τ τ' h h' e _)))) (b (z τ')) (b (z τ))
    rw [e₁, e₁, Matrix.map_mul, Matrix.map_mul, map_canonical_polynomial, mul_assoc, ← mul_sub] at this
    rw [bilinear_left_cancel (Q _).1 this, Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← map_matrix_ad]
    congr 3
    ext c
    simp [(hz τ h).2, (hz τ' h').2]
  obtain ⟨K, hK⟩ : ∃ K : (Fin m → B) → transform_compatible n B → transform_compatible n B, ∀ τ k, K τ k = g⁻¹ * valuation_of_directional_difference p H μ (k.map φ) * g₁ (z τ) := ⟨_, fun _ _ => rfl⟩
  have adjoint_commutator_estimate : ∀ (T : Type) [CommRing T] (q : B →+* T) τ k, IsRegular (p : T) → RingBifiltration H μ ((k.map φ).map q) →
      ((bounded_bilinear_relation_complexity p H μ B * g * k).map q = (k.map φ * G₁ (z τ)).map q ↔ (K τ k).map q = k.map q) := fun T _ q τ k r f => by
    simp only [hK, e₁, Matrix.map_mul, map_canonical_polynomial, map_matrix_mem_circuit, map_weighted_eval_sum_iff (analytic_at_det_of_entries g1), ← mul_assoc, (E.map q).directional_difference_product_bound f]
    simp only [mul_assoc]
    exact ⟨fun h => by rw [← bilinear_left_cancel r h, nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix g1 q))],
      fun h => by rw [← h, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix g1 q))]⟩
  have K0 := (adjoint_commutator_estimate _ (mk (J ^ 1)) (z₀ ∘ a.t) k₀ (Q 1).1 (induced_homology_map (induced_homology_map mul_106 _) _)).1 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (adjoint_conjugate_bracket_coordinates.symm ▸ hG z₀))
  have vK : ∀ r τ τ' k k', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ (r + 1)) →
      growth_subalgebra.coordinate_integrality_condition_1 (J ^ (r + 1)) k k' → (K τ k).map (mk (J ^ (r + 2))) =
        (K τ' k' - K τ' k' * ad H.L B (∑ j, (τ j - τ' j) • fun c => z τ' (a.A j c))).map (mk (J ^ (r + 2))) :=
    fun r τ τ' k k' h h' e e' => by
      rw [hK, hK, mul_assoc _ (g₁ _), ← mul_sub, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul (L := _ * _), Matrix.map_mul (L := g⁻¹),
        vr r τ τ' h h' e, map_matrix_mem_circuit, map_matrix_mem_circuit, show (k.map φ).map (mk (J ^ (r + 2))) = (k'.map φ).map (mk _) from
          Matrix.ext fun u v => Ideal.Quotient.eq.2 (map_sub φ _ _ ▸ j r (e' u v))]
  have submodule_size_bound : ∀ r (I : Ideal B) τ τ' k k', J ^ (r + 2) ≤ I → (∀ i, τ i - τ' i ∈ I) → (∀ i, τ i - z₀ (a.t i) ∈ J) →
      (∀ i, τ' i - z₀ (a.t i) ∈ J) → (∀ i, τ i - τ' i ∈ J ^ (r + 1)) → growth_subalgebra.coordinate_integrality_condition_1 (J ^ (r + 1)) k k' →
      (K τ k).map (mk I) = (K τ' k').map (mk I) := fun r I τ τ' k k' le i h h' e e' => by
    refine (congrArg (·.map (factor le)) (vK r τ τ' k k' h h' e e')).trans (show Matrix.map _ (mk I) = _ from ?_)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← map_matrix_ad, show mk I ∘ _ = 0 from funext fun c => eq_zero_iff_mem.2 (by
      rw [Finset.sum_apply]; exact sum_mem fun j _ => I.mul_mem_right _ (i j)), L.ad_zero_2, mul_zero, sub_zero]
  have K1 : ∀ τ k, (∀ i, τ i - z₀ (a.t i) ∈ J) → growth_subalgebra.coordinate_integrality_condition_1 J k k₀ → (K τ k).map (mk J) = k₀.map (mk J) := fun τ k h e =>
    (submodule_size_bound 0 J τ (z₀ ∘ a.t) k k₀ (Ideal.pow_le_self two_ne_zero) h h (fun i => by simp) (by simpa using h) (by simpa using e)).trans
      (congrArg (·.map (factor (Ideal.pow_le_self one_ne_zero))) K0)
  have u := E.bifiltration_bound_is_unit shifted_commutator_sandwich_eq_zero mul_106
  have d := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin m) B, M = of fun i j => z₀ (a.A i (e j).1) := ⟨_, rfl⟩
  have matrix_directional_derivative : IsUnit M.det := by
    have := translated_coordinate_estimate.map z₀
    rw [RingHom.map_det] at this
    exact hM ▸ this
  obtain ⟨F, hF⟩ : ∃ F : (Fin m → B) → transform_compatible n B → Fin m → B, ∀ τ k j,
    F τ k j = (((exists_computable_bound H μ k₀)⁻¹ * lie_coordinate_transform H μ B * K τ k) *ᵥ E.h) (e j).1 := ⟨_, fun _ _ _ => rfl⟩
  have mv : ∀ (I : Ideal B) (N N' : transform_compatible n B) (v v' : complex_coordinate_condition n B), N.map (mk I) = N'.map (mk I) → mk I ∘ v = mk I ∘ v' → ∀ U c,
      ((U * N) *ᵥ v) c - ((U * N') *ᵥ v') c ∈ I := fun I N N' v v' e e' U c => Ideal.Quotient.eq.1 (congrFun
    (show mk I ∘ _ = mk I ∘ _ by rw [← map_mul_vec_comp_eq_comp_mul_vec, ← map_mul_vec_comp_eq_comp_mul_vec, Matrix.map_mul, Matrix.map_mul, e, e']) c)
  have homogeneous_eval_ne_zero_and_place : ∀ (I : Ideal B) (v : Fin m → B), (∀ i, v i ∈ I) → ∀ i, (v ᵥ* M⁻¹) i ∈ I := fun I v h i =>
    show ∑ j, v j * M⁻¹ j i ∈ I from sum_mem fun j _ => I.mul_mem_right _ (h j)
  have fixed_subfield : ∀ τ k, (∀ i, τ i - z₀ (a.t i) ∈ J) → growth_subalgebra.coordinate_integrality_condition_1 J k k₀ → ∀ i, (τ + F τ k ᵥ* M⁻¹) i - z₀ (a.t i) ∈ J := fun τ k h e i => by
    rw [Pi.add_apply, add_sub_right_comm]
    refine add_mem (h i) (homogeneous_eval_ne_zero_and_place J _ (fun j => ?_) i)
    have := mv J _ _ E.h _ (K1 τ k h e) rfl ((exists_computable_bound H μ k₀)⁻¹ * lie_coordinate_transform H μ B)
    simp only [← mulVec_mulVec, E.lie_transform_mul_vec_eq_zero_1 mul_106, mulVec_zero, Pi.zero_apply, sub_zero, hF] at this ⊢
    exact this _
  have is_compatible_lie_extension : (exists_computable_bound H μ k₀)⁻¹ * lie_coordinate_transform H μ B * (k₀ * canonical_transform H μ B) = -lie_coordinate_transform H μ B := by
    rw [mul_assoc, ← mul_assoc _ k₀, ← (E.lie_transform_mul_absorb.1 mul_106).1, ← coordinate_transform_mul.1, mul_assoc, nonsing_inv_mul_cancel_left _ _ d, canonical_transform, lie_coordinate_transform,
      diagonal_mul_diagonal, diagonal_neg]
    congr; ext i; split_ifs with c <;> simp [*]
  have constraint_indicator_product : ∀ r τ τ' k k', (∀ i, τ i - z₀ (a.t i) ∈ J) → (∀ i, τ' i - z₀ (a.t i) ∈ J) → growth_subalgebra.coordinate_integrality_condition_1 J k' k₀ →
      (∀ i, τ i - τ' i ∈ J ^ (r + 1)) → growth_subalgebra.coordinate_integrality_condition_1 (J ^ (r + 1)) k k' →
      ∀ i, (τ + F τ k ᵥ* M⁻¹) i - (τ' + F τ' k' ᵥ* M⁻¹) i ∈ J ^ (r + 2) := fun r τ τ' k k' h h' c e₀ e' i => by
    rw [← Pi.sub_apply, add_sub_add_comm, ← sub_vecMul, ← vecMul_one (τ - τ'), ← mul_nonsing_inv M matrix_directional_derivative, ← vecMul_vecMul, ← add_vecMul]
    refine homogeneous_eval_ne_zero_and_place _ _ (fun j => ?_) i
    have t1 := mv _ _ _ E.h _ (vK r τ τ' k k' h h' e₀ e') rfl ((exists_computable_bound H μ k₀)⁻¹ * lie_coordinate_transform H μ B) (e j).1
    have t2 := sum_mem fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_mul (e₀ i) (mv J (K τ' k' * canonical_transform H μ B) (k₀ * canonical_transform H μ B)
      (fun c => z τ' (a.A i c)) (fun c => z₀ (a.A i c)) (by rw [Matrix.map_mul, Matrix.map_mul, K1 τ' k' h' c]) (funext fun c =>
        Ideal.Quotient.eq.2 (by simpa [adjoint_conjugate_bracket_coordinates] using dyadic_quadratic_valuation_bound 1 τ' (z₀ ∘ a.t) h' (fun i => by simp) (by simpa using h') _))
      ((exists_computable_bound H μ k₀)⁻¹ * lie_coordinate_transform H μ B) (e j).1)
    rw [mul_sub, sub_mulVec, ← mul_assoc, ← mulVec_mulVec E.h _ (ad H.L B _), L.ad_mul_vec_eq_neg_swap, E.adjoint_eq_canonical_transform, mulVec_neg, mulVec_mulVec,
      mul_assoc _ (K τ' k'), mulVec_sum] at t1
    rw [is_compatible_lie_extension, ← pow_succ] at t2
    simp only [Pi.sub_apply, Pi.neg_apply, ← hF, Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, neg_mulVec,
      show ∀ v, (lie_coordinate_transform H μ B *ᵥ v) (e j).1 = v (e j).1 from fun v => by simp [lie_coordinate_transform, mulVec_diagonal, (e j).2.1]] at t1 t2
    rw [hM]
    exact addition_formula_derivatives _ _ _ _ _ (add_mem t1 t2)
  obtain ⟨v, ⟨v1, v2⟩, unflatten_column⟩ := fix' J (ι := Fin m ⊕ Fin n × Fin n) (fun v => Sum.elim
      (v ∘ .inl + F (v ∘ .inl) (of fun i j => v (.inr (i, j))) ᵥ* M⁻¹) fun x =>
        K (v ∘ .inl + F (v ∘ .inl) (of fun i j => v (.inr (i, j))) ᵥ* M⁻¹) (of fun i j => v (.inr (i, j))) x.1 x.2)
    (Sum.elim (z₀ ∘ a.t) fun x => k₀ x.1 x.2) (by
      have := fixed_subfield (z₀ ∘ a.t) k₀ (fun i => by simp) fun _ _ => by simp
      rintro (i | ⟨i, j⟩)
      exacts [this i, Ideal.Quotient.eq.1 (congrFun₂ (K1 _ k₀ this fun _ _ => by simp) i j)]) fun r v v' h h' e => by
    have f := constraint_indicator_product r (v ∘ .inl) (v' ∘ .inl) (of fun i j => v (.inr (i, j))) (of fun i j => v' (.inr (i, j))) (fun i => h (.inl i))
      (fun i => h' (.inl i)) (fun i j => h' (.inr (i, j))) (fun i => e (.inl i)) fun i j => e (.inr (i, j))
    rintro (i | ⟨i, j⟩)
    exacts [f i, Ideal.Quotient.eq.1 (congrFun₂ (submodule_size_bound r _ _ _ _ _ le_rfl f (fixed_subfield _ _ (fun i => h (.inl i)) fun i j => h (.inr (i, j)))
      (fixed_subfield _ _ (fun i => h' (.inl i)) fun i j => h' (.inr (i, j))) (fun i => Ideal.pow_le_pow_right (r + 1).le_succ (f i))
        fun i j => e (.inr (i, j))) i j)]
  obtain ⟨τ, k, rfl⟩ : ∃ (τ : Fin m → B) (k : transform_compatible n B), v = Sum.elim τ fun x => k x.1 x.2 :=
    ⟨v ∘ .inl, of fun i j => v (.inr (i, j)), funext fun x => by cases x <;> rfl⟩
  have t0 : ∀ i, τ i - z₀ (a.t i) ∈ J := fun i => v1 (.inl i)
  have c0 : growth_subalgebra.coordinate_integrality_condition_1 J k k₀ := fun i j => v1 (.inr (i, j))
  have t1 : τ + F τ k ᵥ* M⁻¹ = τ := funext fun i => congrFun v2 (.inl i)
  have t2 : K (τ + F τ k ᵥ* M⁻¹) k = k := Matrix.ext fun i j => congrFun v2 (.inr (i, j))
  rw [t1] at t2
  have lim : ∀ b, (∀ r, mk (J ^ (r + 1)) b = 0) → b = 0 := fun b h => finite_scale_index.SelfAdjointLieProjection.eq_zero_of_mem_all_ideal_powers (I := J) fun r =>
    Ideal.pow_le_pow_right r.le_succ (eq_zero_iff_mem.1 (h r))
  have exi_122 : k.map (mk (J ^ (0 + 1))) = k₀.map (mk _) := Matrix.ext fun i j => Ideal.Quotient.eq.2 (by simpa using c0 i j)
  have evr_100 : ∀ r, k.map (mk (J ^ (r + 2))) = g⁻¹.map (mk _) * valuation_of_directional_difference p H μ ((k.map (mk _)).map (ψ r)) * (g₁ (z τ)).map (mk _) := fun r => by
    rw [show (k.map (mk _)).map (ψ r) = (k.map φ).map (mk _) from Matrix.ext fun i j => hψ r _, ← map_matrix_mem_circuit, ← Matrix.map_mul,
      ← Matrix.map_mul, ← hK, t2]
  have sp : ∀ r, GermExpressionBound H Λ (k.map (mk (J ^ (r + 1)))) := fun r => by
    induction r with
    | zero => exact exi_122 ▸ (map_aeval_matrix shifted_commutator_sandwich_eq_zero _).2
    | succ r ih => exact evr_100 r ▸ GermExpressionBound.mul (H := H) (S := Λ) (T := Λ) (U := Λ) (GermExpressionBound.mul (H := H) (S := Λ) (U := Λ) (map_aeval_matrix (eval_fixed_of_mem g1) _).2
        (germ_bound_directional_difference (ih.map _)) fun _ s _ t => Λ.add_mem s t) (map_aeval_matrix (a₁ _) _).2 fun _ s _ t => Λ.add_mem s t
  replace sp : GermExpressionBound H Λ k := fun i j c => by_contra fun q => c (lim _ fun r => by_contra fun y => q (sp r i j y))
  have frame_residual : lie_coordinate_transform H μ B *ᵥ k *ᵥ E.h = 0 := by
    have y : (exists_computable_bound H μ k₀)⁻¹ *ᵥ lie_coordinate_transform H μ B *ᵥ k *ᵥ E.h = 0 := funext fun c => by_contra fun q => q (by
      have := congrFun (congrArg (· ᵥ* M) (add_eq_left.1 t1)) (e.symm ⟨c, E.exists_nonzero_coeff_dvd_by_root shifted_commutator_sandwich_eq_zero.2 u sp c q⟩)
      rwa [vecMul_vecMul, nonsing_inv_mul _ matrix_directional_derivative, vecMul_one, zero_vecMul, hF, t2, e.apply_symm_apply, ← mulVec_mulVec,
        ← mulVec_mulVec] at this)
    rw [← one_mulVec (_ *ᵥ _), ← mul_nonsing_inv _ d, ← mulVec_mulVec, y, mulVec_zero]
  have c1 : k.map (mk J) = k₀.map (mk J) := Matrix.ext fun i j => Ideal.Quotient.eq.2 (c0 i j)
  have h_loc_6929 := E.is_unit_of_quotient_tests (IsAdicComplete.le_jacobson_bot J) (g := k) (by rw [c1]; exact is_unit_map_matrix_invariant u _)
  have prepend_two_weights : ∀ r, valuation_transform_condition H Λ (k.map (mk (J ^ (r + 1)))) ∧ RingBifiltration H μ (k.map (mk (J ^ (r + 1)))) := fun r => by
    induction r with
    | zero => exact exi_122 ▸ ⟨map_aeval_matrix shifted_commutator_sandwich_eq_zero _, induced_homology_map mul_106 _⟩
    | succ r ih =>
      have E' := E.map (mk (J ^ (r + 2)))
      have : valuation_transform_condition H Λ (k.map (mk (J ^ (r + 2)))) := evr_100 r ▸ siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (map_aeval_matrix (eval_fixed_of_mem g1) _)
        (E'.valuation_transform_of_commute (Q _).1 (map_aeval_matrix ih.1 _) (E'.directional_difference_product_bound (induced_homology_map ih.2 _)))) (map_aeval_matrix (a₁ _) _)
      exact ⟨this, E'.trace_minimizer_condition this (is_unit_map_matrix_invariant h_loc_6929 _) (by
        rw [← E.map_paired_representation (mk _) E', map_mul_vec_comp_eq_comp_mul_vec, ← map_lie_coordinate_transform_1 (mk (J ^ (r + 2))), map_mul_vec_comp_eq_comp_mul_vec, frame_residual]; rfl)⟩
  have coordinate_bound_of_growth : RingBifiltration H μ k := fun i j h => lim _ fun r => (prepend_two_weights r).2 i j h
  refine ⟨(z τ, k), ⟨⟨⟨⟨(isUnit_iff_isUnit_det _).2 (abs_val_eq_one_of_valuation_eq_one (IsAdicComplete.le_jacobson_bot J) (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, c1]; exact analytic_at_det_of_entries (map_aeval_matrix shifted_commutator_sandwich_eq_zero _))), fun x => Matrix.ext fun i j =>
      sub_eq_zero.1 (lim _ fun r => ?_)⟩, sp⟩, coordinate_bound_of_growth, _, hG _, (adjoint_commutator_estimate B (RingHom.id B) τ k P.1 (induced_homology_map coordinate_bound_of_growth φ)).2 t2⟩, fun f => by
        simpa [adjoint_conjugate_bracket_coordinates] using dyadic_quadratic_valuation_bound 1 τ (z₀ ∘ a.t) t0 (fun i => by simp) (by simpa using t0) f, c0⟩, ?_⟩
  · have := (prepend_two_weights r).1.1.2 (mk _ ∘ x)
    rw [map_mul_vec_comp_eq_comp_mul_vec, map_matrix_ad, map_matrix_ad, ← Matrix.map_mul, ← Matrix.map_mul] at this
    exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this i j))
  rintro ⟨x, k'⟩ ⟨⟨-, f', G', b, c'⟩, m', c''⟩
  have ex : z (x ∘ a.t) = x := (o.exists_unique_adic_variable_lift B _ c differential_lie_comparison_reindex z₀ _ fun i => Ideal.mem_sup_right (m' _)).unique (hz _ fun i => m' _)
    ⟨fun f => Ideal.mem_sup_right (m' f), fun _ => rfl⟩
  have s2 : K (x ∘ a.t) k' = k' := (adjoint_commutator_estimate B (RingHom.id B) _ k' P.1 (induced_homology_map f' φ)).1 (by rw [ex, ← h_mem_1032 x G' b]; exact c')
  have s1 : x ∘ a.t + F (x ∘ a.t) k' ᵥ* M⁻¹ = x ∘ a.t := by
    rw [show F (x ∘ a.t) k' = 0 from funext fun j => by
      rw [hF, s2, ← mulVec_mulVec, ← mulVec_mulVec, E.lie_transform_mul_vec_eq_zero_1 f', mulVec_zero]; rfl, zero_vecMul, add_zero]
  have := unflatten_column (Sum.elim (x ∘ a.t) fun y => k' y.1 y.2) ⟨by rintro (i | ⟨i, j⟩); exacts [m' _, c'' i j], funext fun y => by
    rcases y with i | ⟨i, j⟩
    exacts [congrFun s1 i, congrFun₂ ((congrArg (K · k') s1).trans s2) i j]⟩
  exact Prod.ext (ex.symm.trans (congrArg z (funext fun i => congrFun this (.inl i))))
    (Matrix.ext fun i j => congrFun this (.inr (i, j)))

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
