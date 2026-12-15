import P.ExistsBoundedHomogeneousReduction_M39974
import P.CommutingNilpotentDerivationReduction_M03163

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.UniformTestBounds

open IntermediateFieldIndependence_2 DynamicalSetting_1 Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem residue_mul_eq_zero_of_gap_relations (h : Scheme.UniformSectionFrameBounds Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, algebra_map_mem_nonunits_iff h, ValuationSubring.coe_mem_nonunits_iff]

theorem frame_reciprocal_identity (h : Scheme.UniformSectionFrameBounds Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, residue_mul_eq_zero_of_gap_relations h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem ideal_relation_condition.up {A B : Set E} (h : ideal_relation_condition A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : IsSaturated_1 V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (algebra_map_mem_nonunits_iff fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ mul_vec_eq_zero_of_det_ne_zero)
  rwa [map_mul, inv_mul_cancel_left₀ (inverse_mem_of_not_nonunit s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (weighted_bounds_mul a.1 b.2) (weighted_bounds_mul b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem is_saturated_flat (D : Derivation E K K) : IsSaturated_1 V (flat V D) := fun s a b =>
  ⟨(inverse_mem_of_not_nonunit b).2, D.leibniz_inv s ▸ weighted_bounds_mul (neg_mem (pow_mem (inverse_mem_of_not_nonunit b).2 2)) a.2⟩

end

structure WittCoordinateLift {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra base_field K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring base_field) where
  i : Fin n
  P : Place_1 base_field K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap base_field K (π b) ∈ P.R.nonunits

theorem exists_quartic_duplication_matrix : valuation_extension_condition_5 := by
  intro hS hL exists_rational_intertwiner_of_weight_vanishing sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he eva_108
  replace exists_rational_intertwiner_of_weight_vanishing := fun j => exists_rational_intertwiner_of_weight_vanishing F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have norm_leading_coeff_mul_le := ((commuting_nilpotent_derivation_reduction hS hL).submodule_independence_1 F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap base_field K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have exists_ring_maps_with_nilpotent_images : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F base_field a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F base_field K a)
  have mul_pair_indexed_matrix_apply : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have norm_bound_operator_action : ∀ W : ValuationSubring K, Scheme.UniformSectionFrameBounds Q W → Scheme.UniformSectionFrameBounds O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from exists_ring_maps_with_nilpotent_images a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    algebra_map_mem_nonunits_iff fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have perturbed_intersection_bound : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → IsSaturated_1 W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.perturbed_intersection_bound i j).1.up (fun x l => a (mul_pair_indexed_matrix_apply i x l)) (fun x l => b (mul_pair_indexed_matrix_apply j x l)) s
      fun x l => k (mul_pair_indexed_matrix_apply j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.perturbed_intersection_bound i j).2 (W.comap φ) (fun x l => a (mul_pair_indexed_matrix_apply i x l)) fun x l => b (mul_pair_indexed_matrix_apply j x l)
  have aev_100 : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.aev_100, map_div₀, hd]
  have gen : ∀ j (P : Place_1 base_field K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.valuation_pow_degree_le_of_total_degree_le (φ (θ j)) = -X.K P := fun j P h => by
    have o : SmoothCurve_1.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from exists_ring_maps_with_nilpotent_images a ▸ P.coefficient_map_eq _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (mul_pair_indexed_matrix_apply j x l)
    obtain ⟨b, evr_100, blm_100⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at blm_100
    refine ⟨⟨⟨b, evr_100⟩, aev_100 j _ ▸ blm_100⟩, ?_⟩
    obtain ⟨z, D, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := exists_bounded_homogeneous_reduction hL X P
    have sp := abs_bound_of_valuation.mem_span_of_valuation_tests hS hK hadj
    have := (hS.algebra_condition F K₀ base_field K hK abs_bound_of_valuation.base_field_is_algebraic_1 hadj).1
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := abs_bound_of_valuation.exists_commuting_lattice_unit (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.coefficient_map_eq a) l) (sp a))) map_zeta_ratio_inv_action D determinant_product_equations_of_fintype
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y mixed_anticommutator_eq_scaled_delta
    rw [map_div₀, ← hd, unit_equation_ratio_height_le, hL.field_algebra_condition_4, P.filtration_iff_le_valuation (div_ne_zero (mul_ne_zero four_tuple_coordinates y2) (t0 j)),
      P.ord_div hL.intermediate_field_polynomial_condition_holds_6 (mul_ne_zero four_tuple_coordinates y2) (t0 j), hL.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ four_tuple_coordinates y2] at l
    rw [unit_equation_ratio_height_le, mul_comm, mul_div_assoc] at blm_100
    have := mt (weighted_bounds_mul (abs_bound_of_valuation.derivation_mem_local_ring hL P map_zeta_ratio_inv_action D determinant_product_equations_of_fintype _ (h' evr_100))) blm_100
    rw [← order_one_iff_nonunit hL, P.filtration_iff_le_valuation (div_ne_zero four_tuple_coordinates (t0 j)), P.ord_div hL.intermediate_field_polynomial_condition_holds_6 four_tuple_coordinates (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have h_loc_879 : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (exists_ring_maps_with_nilpotent_images a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have h_loc_21324 : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have h_inj_24 : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, h_loc_21324, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using h_loc_21324 j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using h_loc_21324 j ⟨a, k⟩ 1⟩
  choose V hV using fun P : Place_1 base_field K => exists_local_retraction_stalk Q P.coefficient_map_eq fun a k =>
    ⟨_, (order_one_iff_nonunit hL ..).1 (P.sub_residue_mem_next hL.field_extension_condition_31 ((hL.field_algebra_condition_4 ..).1 k))⟩
  have on : ∀ p : WittCoordinateLift K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).exists_field_extension_of_integral a).2
  have finset_condition_4 := fun (p : WittCoordinateLift K B Q) b => eventually_le_of_submodule_le (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : WittCoordinateLift K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := exists_rational_intertwiner_of_weight_vanishing j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (order_one_iff_nonunit hL ..).1 (P.sub_residue_mem_next hL.field_extension_condition_31 (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have sta_101 : ∀ p p' : WittCoordinateLift K B Q, (∃ j, A j ≤ mab_100 Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := perturbed_intersection_bound p.i j _ _ (on p) (fun x l => (k l).1) (saturated_of_uniform_section_bounds (hV _).exists_field_extension_of_integral (hV _).exists_field_extension_of_integral) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (mul_pair_indexed_matrix_apply _ b b.2)
      move (hV _).exists_field_extension_of_integral (hV _).exists_field_extension_of_integral (finset_condition_4 p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, exists_uniform_weight_relation, rel, ⟨q₀, unit⟩, node⟩ := exists_independent_subfamily_span_eq (fun (p : WittCoordinateLift K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ mab_100 Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := sta_101 p p' k
      have u0 := ratio _ _ _ (on p') shifted_commutator_sandwich_eq_zero
      obtain ⟨-, -, u, u1, mem_subfield_of_algebraic_sequence, -⟩ := (hV _).mab_100 u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (frame_reciprocal_identity (hV _).exists_field_extension_of_integral (mul_106 _) ?_).trans (map_mul _ _ _)⟩
      convert mul_sub_mul_mem_nonunits (mul_mem u0 u0) (on p' (mul_pair_indexed_matrix_apply _ _ (g _ j).2)) (mul_sub_mul_mem_nonunits u0 u0 mem_subfield_of_algebraic_sequence mem_subfield_of_algebraic_sequence) (finset_condition_4 p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (abs_100 F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (algebra_map_mem_nonunits_iff hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have h_loc_21154 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 mem_subfield_of_algebraic_sequence using h
        obtain ⟨v, wed_100⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := NumberFieldAbsoluteValues.exists_prime_le_of_derivative_det_not_mem hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (wed_100.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ h_loc_21154)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (wed_100.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (mem_subfield_of_algebraic_sequence i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ h_loc_21154 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, tez_100, twm_100⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (mul_pair_indexed_matrix_apply i _ (g i l).2)
      obtain ⟨k, shifted_commutator_sandwich_eq_zero, ⟨ε, h_loc_22067, h_loc_16105⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := weighted_bounds_mul (mul_mem l (tez_100 ((B i).algebraMap_mem y))) (twm_100 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact one_not_mem_nonunits this, fun l => tez_100 ((B i).algebraMap_mem ⟨x, l⟩)⟩, tez_100⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [h_inj_24 i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.field_algebra_condition_4 ..).1
          (le i P.R.toSubring (fun b k => (hL.field_algebra_condition_4 ..).2 (h b k)) (fun a _ => P.coefficient_map_eq a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ shifted_commutator_sandwich_eq_zero
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, h_inj_24 i ?_⟩
        rw [map_mul, h_loc_21324, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => mul_pair_indexed_matrix_apply i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (h_loc_879 i a))).trans (h_loc_22067 _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => h_loc_16105 ?_⟩
      rw [show (⟨_, shifted_commutator_sandwich_eq_zero⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, h_loc_21324, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, h_loc_22067, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => eva_108 l l' fun b => by
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := sta_101 ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (finset_condition_4 ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := (S.perturbed_intersection_bound (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => shifted_commutator_sandwich_eq_zero (mul_pair_indexed_matrix_apply _ x k))
        (fun x k => o (mul_pair_indexed_matrix_apply _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, mul_vec_eq_zero_of_det_ne_zero⟩, fun z => s2 ((cm ..).1 ((smod_iff_pow_dvd_sub (o' ⟨s, s1⟩)).2
        ((residue_mul_eq_zero_of_gap_relations (hV _).exists_field_extension_of_integral).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine frame_reciprocal_identity (hV _).exists_field_extension_of_integral ?_ (o' _)
      simpa using mul_sub_mul_mem_nonunits (o (mul_pair_indexed_matrix_apply _ s s1)) (shifted_commutator_sandwich_eq_zero (mul_pair_indexed_matrix_apply _ _ b.2)) (o' ⟨s, s1⟩) (mul_106 b)) (by simpa only [← hr] using dep)
  have h_loc_2138 := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := evaluation_at_injective_places hL (P := fun q => (p q).P) (fun q q' k => exists_uniform_weight_relation q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).mab_100 (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (h_loc_2138 q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (norm_leading_coeff_mul_le ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, exists_ring_maps_with_nilpotent_images, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have mul_eq_map_inv_of_inv_eq : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine valuation_specialization (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => exists_uniform_weight_relation q q' ⟨j, k⟩) (fun W k => (S.cover _ (norm_bound_operator_action W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) perturbed_intersection_bound (fun j W tez_100 twm_100 => ?_) (fun j ⟨W, tez_100, twm_100⟩ z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le => ?_)
    (fun j q k z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => ?_) fun k s s1 s2 mul_vec_eq_zero_of_det_ne_zero => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (h_loc_879 j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := S.relative_function_field_iff_valuation_patch_cover _ (norm_bound_operator_action W tez_100)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => mul_pair_indexed_matrix_apply j _ (s1 j).1, (mul_vec_eq_zero_of_det_ne_zero _ j fun x k => twm_100 (mul_pair_indexed_matrix_apply j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => twm_100 (mul_pair_indexed_matrix_apply j x k)) s2 (saturated_of_uniform_section_bounds tez_100 tez_100) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(tez_100 a).2 l, (tez_100 a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (mul_vec_eq_zero_of_det_ne_zero _ j fun x l => k (mul_pair_indexed_matrix_apply j x l)).2 l y⟩
  · obtain ⟨k, shifted_commutator_sandwich_eq_zero, -, U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, b, evr_100, blm_100⟩ := (sc j).1 ⟨_, norm_bound_operator_action W tez_100, fun x k => twm_100 (mul_pair_indexed_matrix_apply j x k)⟩ _ unit_equation_ratio_height_le fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.field_algebra_condition_4 ..).2 (h b k)) fun a _ => P.coefficient_map_eq a
      rw [← hL.field_algebra_condition_4]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact mul_eq_map_inv_of_inv_eq _ j z ▸ mul_mem (ratio _ _ _ h' (h_loc_2138 q)) ((even_height_decomposition (f2 q z (determinant_product_equations_of_fintype q h'))).2 (mul_mem ((p q).P.coefficient_map_eq _)
          (derivation_mem_of_is_algebraic hL (t0 _) (gen _ _ (h_loc_2138 q)).2 (h' map_zeta_ratio_inv_action))))
      · exact mul_mem ((hL.field_algebra_condition_4 ..).2 (add_neg_cancel (X.K P) ▸ P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (f1 P k) (.inr (gen j P h').2.ge)))
          (h' map_zeta_ratio_inv_action)
    rw [Algebra.smul_def, ← mul_assoc] at shifted_commutator_sandwich_eq_zero triple_sub_one_mul_eq_zero
    exact ⟨k, shifted_commutator_sandwich_eq_zero, U, u1, le j U.toSubring mem_subfield_of_algebraic_sequence fun a => (u1 a).2, triple_sub_one_mul_eq_zero, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (mul_pair_indexed_matrix_apply j b evr_100); blm_100 a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_eq_map_inv_of_inv_eq _ j z ▸ weighted_bounds_mul (ratio _ _ _ k (on _)) ((smod_iff_pow_dvd_sub (eventually_le_of_submodule_le (hV _).le (f2 q z determinant_product_equations_of_fintype))).2 (e z ▸
      (perturbed_intersection_bound j _ _ _ k (on (p q)) (is_saturated_flat _) (le _ _ (fun b l => ⟨on _ (mul_pair_indexed_matrix_apply _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) map_zeta_ratio_inv_action).2))
    rw [e, aev_100 _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ weighted_bounds_mul (on _ (mul_pair_indexed_matrix_apply _ _ (δ _ _).2))
        ((residue_mul_eq_zero_of_gap_relations (hV _).exists_field_extension_of_integral).1 ((residue_eq_zero_iff _).2 h))
    · refine weighted_bounds_mul (k (mQ j _ (a q).2)) ((smod_iff_pow_dvd_sub (finset_condition_4 _ _)).2 ((residue_mul_eq_zero_of_gap_relations (hV _).exists_field_extension_of_integral).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize h_loc_2138 q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (integral_frame_root_estimate p.P.coefficient_map_eq (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [h_loc_879]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [h_loc_21324, ρ, mul_sub, c, φ, π] using weighted_bounds_mul (p.P.coefficient_map_eq a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (mul_vec_eq_zero_of_det_ne_zero _ (sub_mem (mul_pair_indexed_matrix_apply _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine cancel_nonzero_differentiable_factor (absorb_constant_into_power (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((smod_iff_pow_dvd_sub (eventually_le_of_submodule_le (hV _).le σ2)).trans
      (algebra_map_mem_nonunits_iff (hV _).exists_field_extension_of_integral)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ h_loc_2138).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, aev_100] at this
      convert weighted_bounds_mul (p.P.coefficient_map_eq k) (add_mem (weighted_bounds_mul (h_loc_2138 s1) this) (weighted_bounds_mul (p.P.coefficient_map_eq (a q₀))
        (mul_sub_mul_mem_nonunits (h_loc_2138 s1) (h_loc_2138 (mul_pair_indexed_matrix_apply _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := exists_taylor_dominance π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (h_inj_24 _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, h_loc_21324, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end w_arith.ValuedFieldExtensions_5.UniformTestBounds
