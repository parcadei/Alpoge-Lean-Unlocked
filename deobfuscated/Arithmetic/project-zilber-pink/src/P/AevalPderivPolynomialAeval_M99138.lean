import P.LieRepresentationOfAdjointGeneration_M57436

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N
open Polynomial SiegelGeometry.scalar_extension_condition_1
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] {j : R →+* L} {π : R} {O W : ValuationSubring L}

def valuation_subring_element_condition (K : Type) [Field K] [Algebra K L] (j : R →+* L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ g : L ≃ₐ[K] L, GeneratedFunctionAlgebra j O g → g a = a
def SplitInvariantFrame (K : Type) [Field K] [Algebra K L] (j : R →+* L) (W : ValuationSubring L) : Subring L :=
  ⨅ O : {O // EvenAutomorphicFunctionConditions j W O}, O.1.toSubring ⊓ ⨅ g : {g : L ≃ₐ[K] L // GeneratedFunctionAlgebra j O.1 g}, (g.1 : L →+* L).eqLocus (RingHom.id L)
theorem mem_split_invariant_frame_iff {b : L} : b ∈ SplitInvariantFrame K j W ↔ ∀ O, EvenAutomorphicFunctionConditions j W O → b ∈ O ∧ valuation_subring_element_condition K j O b := by
  simp only [SplitInvariantFrame, Subring.mem_iInf, Subring.mem_inf, Subtype.forall]
  rfl
theorem iterate_le_succ_level (h : ∀ x, j x ∈ O) {a : L} (i : j.IsIntegralElem a) : O.valuation a ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((is_integral_adjoin_iff_monic_eval_eq_zero j).1 i O h)
theorem valuation_eq_one_of_sub_lt_one_1 {a b : L} (h : O.valuation (a - b) < 1) (e : O.valuation b = 1) : O.valuation a = 1 := by
  rw [← sub_add_cancel a b, O.valuation.map_add_eq_of_lt_right (e ▸ h), e]
theorem Moc_103.pow_mul_mem_of_span_mul_le (hW : ∀ x, j x ∈ W) {b : L} (h : Moc_103 j W b) : b ∈ W :=
  let ⟨_, _, u, i⟩ := h
  mem_atlas_of_linear_generators u ((is_integral_adjoin_iff_monic_eval_eq_zero j).1 i W hW)
theorem GeneratedFunctionAlgebra.lo (hW : ∀ x, j x ∈ W) {g : L →+* L} (h : GeneratedFunctionAlgebra j W g) {b : L} (l : Moc_103 j W b) : W.valuation (g b - b) < 1 := by
  obtain ⟨a, i, u, i'⟩ := l
  suffices W.valuation (g a * (g b - b)) < 1 by rwa [map_mul, valuation_eq_one_of_sub_lt_one_1 (h a i) u, one_mul] at this
  rw [show g a * (g b - b) = g (a * b) - a * b - (g a - a) * b by rw [map_mul]; ring]
  exact W.valuation.map_sub_lt (h _ i') (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le (h a i) ((W.valuation_le_one_iff _).2 (Moc_103.pow_mul_mem_of_span_mul_le hW ⟨a, i, u, i'⟩)))

variable [Algebra.IsAlgebraic K L] [CharZero K] [IsAlgClosed L]

theorem exists_galois_automorphism_of_residue (hK : ∀ x, j x ∈ Set.range (algebraMap K L)) (h : ∀ x, j x ∈ O) (κ : L →+* L) (hκ : ∀ x, κ (j x) ∈ O)
    (e : ∀ b ∈ Set.range (algebraMap K L), j.IsIntegralElem b → O.valuation (κ b - b) < 1) :
    ∃ g : L ≃ₐ[K] L, GeneratedFunctionAlgebra j O fun a => κ (g a) := by
  have m : ∀ κ : L →+* L, (∀ x, κ (j x) ∈ O) → ∀ a : IC (Set.range j), κ a ∈ O := fun κ h a =>
    (is_integral_adjoin_iff_monic_eval_eq_zero j).1 ((mem_integral_closure_range_iff j).1 a.2) (O.comap κ) h
  have r : ∀ a b : O, IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (O.valuation_lt_one_iff _)
  obtain ⟨g, hg⟩ := exists_action_relating_embeddings (K := K) (A := IC (Set.range j)) (fun g a ha => mem_ic_iff_valuation_subrings.2 fun V hV =>
      mem_ic_iff_valuation_subrings.1 ha (V.comap (g : L →+* L)) (Set.forall_mem_range.2 fun x => by
        obtain ⟨k, e⟩ := hK x
        rw [ValuationSubring.mem_comap, RingHom.coe_coe, ← e, g.commutes, e]
        exact hV _ ⟨x, rfl⟩))
    ((IsLocalRing.residue O).comp ((κ.comp (Subring.subtype _)).codRestrict O (m κ hκ)))
    ((IsLocalRing.residue O).comp ((Subring.subtype _).codRestrict O (m (.id L) h))) fun b hb =>
      (r _ _).2 (e b hb ((mem_integral_closure_range_iff j).1 b.2))
  exact ⟨g, fun a i => (r _ _).1 (hg ⟨a, (mem_integral_closure_range_iff j).2 i⟩).symm⟩

variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem derivation_integral_of_unit_differences (hF : IsFractionFieldImage K j) (h : ∀ x, j x ∈ O) (δ : Derivation ℤ L L) (hδ : ∀ x, δ (j x) ∈ O) {η : L}
    (i : j.IsIntegralElem η) (H : ∀ g : L ≃ₐ[K] L, g η ≠ η → O.valuation (g η - η) = 1) : δ η ∈ O := by
  classical
  have := normal_extension (K := K) (L := L)
  have ii := Algebra.IsIntegral.isIntegral (R := K) η
  refine mem_atlas_of_linear_generators (w := aeval η (derivative (minpoly K η))) ?_ ?_
  · have local_congruence_of_intertwining := (minpoly.monic ii).map (algebraMap K L)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative local_congruence_of_intertwining
      ((mem_roots local_congruence_of_intertwining.ne_zero).2 (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])), map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K η))).mem_erase_iff, mem_roots local_congruence_of_intertwining.ne_zero, IsRoot,
      eval_map_algebraMap] at hr
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' ii.isAlgebraic hr.2
    exact (O.valuation.map_sub_swap _ _).trans (H g hr.1)
  · rw [derivation_eq_sum_pderiv_2 (K := K) δ η, mul_div_cancel₀ _ (abs_val_form_ne_zero η)]
    refine neg_mem (sum_mem fun k _ => mul_mem ?_ (pow_mem ((is_integral_adjoin_iff_monic_eval_eq_zero j).1 i O h) _))
    obtain ⟨x, hx⟩ := hF.mem_of_integral_over_adjoin ((mem_integral_closure_range_iff j).1 (etale_eval_mem_minimal_prime (IC (Set.range j))
      (fun g => (mem_integral_closure_range_iff j).2 (hF.integral_elem_of_field_automorphism g i)) k))
    exact hx ▸ hδ x

open IntermediateField in
theorem derivation_mem_valuation_ring (hF : IsFractionFieldImage K j) (h : Over j π O) {x : ℕ → R} (hx : ∀ m n, π ∣ x m - x n → m = n) (δ : Derivation ℤ L L)
    (hδ : ∀ x, δ (j x) ∈ O) {β : L} (i : j.IsIntegralElem β) (u : valuation_subring_element_condition K j O β) : δ β ∈ O := by
  classical
  have h' := fun x => (h x).1
  have fin := (eventually_eq_of_finite (K := K) β)
  have := exists_galois_extension_of_solution (K := K) (L := L)
  have valuation_det_le_of_span : ∀ η c : L, j.IsIntegralElem c → ∃ m, ∀ g : L ≃ₐ[K] L, O.valuation (g η - η) = 1 ∨ O.valuation (g c - c) = 1 →
      ¬ O.valuation (g (η + j (x m) * c) - (η + j (x m) * c)) < 1 := fun η c is_integrally_closed_mv_polynomial_fin => by
    have := ((eventually_eq_of_finite (K := K) η).prodMk (eventually_eq_of_finite c)).range_finite.to_subtype
    obtain ⟨m, hm⟩ := projection_of_general_position (fun (p : Set.range fun g : L ≃ₐ[K] L => (g η, g c)) m => (O.valuation (p.1.1 - η) = 1 ∨
        O.valuation (p.1.2 - c) = 1) ∧ O.valuation (p.1.1 - η + j (x m) * (p.1.2 - c)) < 1) (by
      rintro ⟨_, g, rfl⟩ m n ⟨a, b⟩ ⟨-, d⟩
      have w : O.valuation (g c - c) = 1 := a.elim (fun a => (iterate_le_succ_level h' ((hF.integral_elem_of_field_automorphism g is_integrally_closed_mv_polynomial_fin).sub j is_integrally_closed_mv_polynomial_fin)).eq_or_lt.resolve_right
        fun l => b.ne (valuation_eq_one_of_sub_lt_one_1 (by rw [add_sub_cancel_left, map_mul]; exact mul_lt_one_of_le_of_lt_3 (h.le _) l) a)) id
      have := O.valuation.map_sub_lt b d
      rw [add_sub_add_left_eq_sub, ← sub_mul, map_mul, w, mul_one, ← map_sub] at this
      exact hx m n ((h _).2.1 this))
    exact ⟨m, fun g a l => hm ⟨_, g, rfl⟩ ⟨a, by rwa [map_add, map_mul, hF.algebraic_adjoin_of_dimension_gap, add_sub_add_comm, ← mul_sub] at l⟩⟩
  have un : ∀ {a}, j.IsIntegralElem a → ∀ g : L ≃ₐ[K] L, ¬ O.valuation (g a - a) < 1 → O.valuation (g a - a) = 1 :=
    fun i g => (iterate_le_succ_level h' ((hF.integral_elem_of_field_automorphism g i).sub j i)).eq_or_lt.resolve_right
  have fx : ∀ c ∈ K⟮β⟯, ∀ g g' : L ≃ₐ[K] L, g β = g' β → g c = g' c := fun c hc g g' e =>
    (adjoin_simple_le_iff (K := ((g : L →+* L).eqLocusField g').toIntermediateField fun k =>
      (g.commutes k).trans (g'.commutes k).symm)).2 e hc
  have wei_130 : ∀ y, j y ∈ K⟮β⟯ := fun y => (hF.mem y).elim fun k e => e ▸ _root_.algebraMap_mem _ k
  have key : ∀ s : Finset L, ∃ η ∈ K⟮β⟯, j.IsIntegralElem η ∧ ∀ g : L ≃ₐ[K] L, g β ∈ s → g β ≠ β →
      O.valuation (g η - η) = 1 := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, j.isIntegralElem_zero, by simp⟩
    | insert y s _ ih =>
      obtain ⟨η, m, h_loc_3930, H⟩ := ih
      obtain ⟨c, com_124, is_integrally_closed_mv_polynomial_fin, hc⟩ : ∃ c ∈ K⟮β⟯, j.IsIntegralElem c ∧ ∀ g : L ≃ₐ[K] L, g β = y → g β ≠ β →
          O.valuation (g c - c) = 1 := by
        by_contra! H
        obtain ⟨g, rfl, ne, -⟩ := H 0 (zero_mem _) j.isIntegralElem_zero
        obtain ⟨g', hg⟩ := exists_galois_automorphism_of_residue (K := K⟮β⟯) (fun y => ⟨⟨_, wei_130 y⟩, rfl⟩) h' (g : L →+* L)
          (fun y => (hF.algebraic_adjoin_of_dimension_gap g y).symm ▸ h' y) (by
            rintro _ ⟨c, rfl⟩ is_integrally_closed_mv_polynomial_fin
            obtain ⟨g', e, -, l⟩ := H c c.2 is_integrally_closed_mv_polynomial_fin
            exact by_contra fun n => l (fx c c.2 _ _ e ▸ un is_integrally_closed_mv_polynomial_fin g n))
        exact ne ((congrArg g (g'.commutes ⟨β, mem_adjoin_simple_self K β⟩)).symm.trans (u (g * g'.restrictScalars K) hg))
      obtain ⟨n, hn⟩ := valuation_det_le_of_span η c is_integrally_closed_mv_polynomial_fin
      have i' := h_loc_3930.add j ((j.isIntegralElem_map (x := x n)).mul j is_integrally_closed_mv_polynomial_fin)
      exact ⟨_, add_mem m (mul_mem (wei_130 _) com_124), i', fun g a b => un i' g (hn g
        ((Finset.mem_insert.1 a).symm.imp (H g · b) (hc g · b)))⟩
  obtain ⟨η, m, h_loc_3930, H⟩ := key fin.range_finite.toFinset
  replace H := fun g => H g (fin.range_finite.mem_toFinset.2 ⟨g, rfl⟩)
  obtain ⟨n, hn⟩ := valuation_det_le_of_span β η h_loc_3930
  have i' := i.add j ((j.isIntegralElem_map (x := x n)).mul j h_loc_3930)
  have d := derivation_integral_of_unit_differences hF h' δ hδ i' fun g ne => un i' g (hn g (.inr (H g fun e => ne
    (fx _ (add_mem (mem_adjoin_simple_self K β) (mul_mem (wei_130 _) m)) g 1 e))))
  rw [map_add, δ.leibniz] at d
  exact (add_mem_cancel_right (add_mem (mul_mem (h' _) (derivation_integral_of_unit_differences hF h' δ hδ h_loc_3930 fun g ne => H g fun e => ne (fx _ m g 1 e)))
    (mul_mem ((is_integral_adjoin_iff_monic_eval_eq_zero j).1 h_loc_3930 O h') (hδ _)))).1 d

theorem aev_100 (hF : IsFractionFieldImage K j) (hπ : Prime π) (h : Over j π O) {x : ℕ → R} (hx : ∀ m n, π ∣ x m - x n → m = n)
    (δ : Derivation ℤ L L) (hδ : ∀ x, δ (j x) ∈ O) {b : L} (hb : b ∈ O) (u : valuation_subring_element_condition K j O b) : δ b ∈ O := by
  obtain ⟨Q, i, e, i'⟩ := exists_column_choice_for_det_product hF hπ h hb
  have u' : valuation_subring_element_condition K j O (Q.eval₂ j b) := fun g hg =>
    eval_mem_weight_filtration (A := (g : L →+* L).eqLocus (RingHom.id L)) (hF.algebraic_adjoin_of_dimension_gap g) (u g hg) Q
  have := derivation_mem_valuation_ring hF h hx δ hδ i' fun g hg => by rw [map_mul, u g hg, u' g hg]
  rw [δ.leibniz] at this
  exact mem_atlas_of_linear_generators e ((add_mem_cancel_right (mul_mem hb (derivation_mem_valuation_ring hF h hx δ hδ i u'))).1 this)

theorem derivation_mem_invariant_frame (hF : IsFractionFieldImage K j) (hx : ∀ π : R, Prime π → ∃ x : ℕ → R, ∀ m n, π ∣ x m - x n → m = n) {δ : Derivation ℤ L L}
    (hδ : ∀ x, ∃ y, δ (j x) = j y) {b : L} (hb : b ∈ SplitInvariantFrame K j W) : δ b ∈ SplitInvariantFrame K j W := mem_split_invariant_frame_iff.2 fun O t => by
  obtain ⟨m, u⟩ := mem_split_invariant_frame_iff.1 hb O t
  obtain ⟨π, hπ, h⟩ := t.1
  exact ⟨aev_100 hF hπ h (hx π hπ).choose_spec δ (fun x => (hδ x).elim fun y e => e ▸ (h y).1) m u,
    fun g hg => by rw [← derivation_commutes_with_aut δ (hF.aev_100 δ hδ), u g hg]⟩

theorem algebraic_descent_of_valuation_tests (hF : IsFractionFieldImage K j) (hx : ∀ π : R, Prime π → ∃ x : ℕ → R, ∀ m n, π ∣ x m - x n → m = n) (hW : ∀ x, j x ∈ W)
    {g : L ≃ₐ[K] L} (hg : GeneratedFunctionAlgebra j W g) : ∃ 𝔟 : Ideal R, (∀ x ∈ 𝔟, W.valuation (j x) < 1) ∧
      (∀ δ : Derivation ℤ L L, (∀ x, ∃ y, δ (j x) = j y) → ∀ x ∈ 𝔟, ∀ y, δ (j x) = j y → y ∈ 𝔟) ∧
      ∀ η ∈ SplitInvariantFrame K j W, ∀ Q : R[X], Q.eval₂ j (g η - η) = 0 → Q.coeff 0 ∈ 𝔟 := by
  have wei_130 : ∀ x, j x ∈ SplitInvariantFrame K j W := fun x => mem_split_invariant_frame_iff.2 fun O ⟨⟨_, _, h⟩, _⟩ => ⟨(h x).1, fun g _ => hF.algebraic_adjoin_of_dimension_gap g x⟩
  have exists_congruent_lift_of_small_coordinates : ∀ b ∈ SplitInvariantFrame K j W, g b ∈ SplitInvariantFrame K j W := fun b hb => mem_split_invariant_frame_iff.2 fun O ⟨⟨π, hπ, h⟩, t⟩ => by
    obtain ⟨o, e⟩ := valuation_comap_lt_one hF h g
    refine (mem_split_invariant_frame_iff.1 hb _ ⟨⟨π, hπ, o⟩, fun a i l => ?_⟩).imp_right fun u k hk => ?_
    · exact sub_sub_cancel (g a) a ▸ W.valuation.map_sub_lt (t _ (hF.integral_elem_of_field_automorphism g i) ((e a).1 l)) (hg a i)
    · simpa using congrArg g (u (g⁻¹ * k * g) fun a i => (e _).2 (by simpa using hk _ (hF.integral_elem_of_field_automorphism g i)))
  have lo : ∀ b ∈ SplitInvariantFrame K j W, Moc_103 j W b := fun b hb => jacobian_minor_criterion_1 hF hW fun O t => (mem_split_invariant_frame_iff.1 hb O t).1
  let 𝔞 : Ideal (SplitInvariantFrame K j W) := Ideal.span (Set.range fun b : SplitInvariantFrame K j W => ⟨g b, exists_congruent_lift_of_small_coordinates b b.2⟩ - b)
  have mul_idempotent_both : ∀ {a b : SplitInvariantFrame K j W}, b ∈ 𝔞 → a.1 = b.1 → a ∈ 𝔞 := fun h e => Subtype.ext e ▸ h
  refine ⟨𝔞.comap (j.codRestrict _ wei_130), fun x h => ?_, fun δ hδ x h y e => ?_, fun η hη Q e => ?_⟩
  · refine Submodule.span_induction (p := fun c _ => W.valuation c.1 < 1) ?_ (by simp) (fun _ _ _ _ => W.valuation.map_add_lt)
      (fun a c _ l => ?_) h
    · rintro _ ⟨b, rfl⟩
      exact GeneratedFunctionAlgebra.lo hW (g := g) hg (lo b b.2)
    · exact (map_mul _ _ _).trans_lt (mul_lt_one_of_le_of_lt_3 ((W.valuation_le_one_iff _).2 ((lo a a.2).pow_mul_mem_of_span_mul_le hW)) l)
  · refine Ideal.mem_comap.2 <| mul_idempotent_both (Submodule.span_induction
      (p := fun (c : SplitInvariantFrame K j W) _ => (⟨δ c.1, derivation_mem_invariant_frame hF hx hδ c.2⟩ : SplitInvariantFrame K j W) ∈ 𝔞) ?_ ?_ (fun a c _ _ p q => ?_) (fun a c m p => ?_) h) e.symm
    · rintro _ ⟨b, rfl⟩
      exact Ideal.subset_span ⟨⟨_, derivation_mem_invariant_frame hF hx hδ b.2⟩, Subtype.ext
        ((map_sub δ _ _).trans (by rw [derivation_commutes_with_aut δ (hF.aev_100 δ hδ)]; rfl)).symm⟩
    · exact mul_idempotent_both 𝔞.zero_mem (map_zero δ)
    · exact mul_idempotent_both (𝔞.add_mem p q) (map_add δ _ _)
    · exact mul_idempotent_both
        (𝔞.add_mem (𝔞.mul_mem_left a p) (Ideal.mul_mem_right ⟨_, derivation_mem_invariant_frame hF hx hδ a.2⟩ _ m)) (δ.leibniz _ _)
  · have := log_height_eval_le_2 (j := j) Q (g η - η)
    rw [e, zero_sub, ← neg_eq_iff_eq_neg] at this
    exact Ideal.mem_comap.2 <| mul_idempotent_both (𝔞.neg_mem (𝔞.mul_mem_left
      ⟨_, eval_mem_weight_filtration wei_130 (sub_mem (exists_congruent_lift_of_small_coordinates η hη) hη) Q.divX⟩ (Ideal.subset_span ⟨⟨η, hη⟩, rfl⟩))) this.symm

end finite_scale_index.N
