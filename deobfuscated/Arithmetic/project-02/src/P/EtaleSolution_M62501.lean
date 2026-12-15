import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : valuation_index_type σ} {G : Finset W} {e : Basis σ K W} {M : σ → is_metric_interpolant K} {E E' : is_metric_interpolant K} {i : σ}

variable (L Ω o G e M E i) in
def EtaleSolution : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, index_precedes o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ pow_mul_mem_of_span_mul_le V (hom_100 E V) (G : Set W)) ∧ polynomial_family_relation (H.image (e.repr · i)) ∧ SamePowerClasses L Ω (is_algebraic_of_mem_adjoin_1 K (H.image (e.repr · i))) (M i + E)

theorem EtaleSolution.mul (h : EtaleSolution L Ω o G e M E i) {R : Finset K} (nR : polynomial_family_relation R) (s : SamePowerClasses L Ω E' (E + is_algebraic_of_mem_adjoin_1 K R)) :
    EtaleSolution L Ω o G e M E' i := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have e1 : (R • H).image (e.repr · i) = R * H.image (e.repr · i) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_smul, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨r, hr, h, hh, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨h, hh, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, hr, h, hh, rfl⟩, by simp⟩
  refine ⟨R • H, fun w hw => ?_, e1 ▸ nR.mul h2, fun V hV => ?_⟩
  · obtain ⟨r, hr, h, hh, rfl⟩ := Finset.mem_smul.mp hw
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => smul_mem_series_bound r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, vanishing_bound_add, mul_comm]
    exact mul_le_mul' le_rfl (matrix_lift_vanishing_bound nR V hr)
  · rw [e1, vanishing_bound_mul nR h2, h3 V hV, vanishing_bound_add, vanishing_bound_add, s V hV, vanishing_bound_add, mul_comm, mul_assoc]

theorem vanishing_bound_of_trdeg (hc : ProjectiveKobayashiChain L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ pow_mul_mem_of_span_mul_le V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬index_precedes o i j}) ∧ w ∈ pow_mul_mem_of_span_mul_le V (γ * hom_100 (is_algebraic_of_mem_adjoin_1 K S) V) (G : Set W)) :
    EtaleSolution L Ω o G e M (is_algebraic_of_mem_adjoin_1 K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, index_precedes o i j → e.repr g j = 0) ∧ ∀ V, g ∈ pow_mul_mem_of_span_mul_le V (hom_100 (is_algebraic_of_mem_adjoin_1 K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (mem_unit_valuation_span hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (mem_unit_valuation_span hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → hom_100 (M i + is_algebraic_of_mem_adjoin_1 K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := exists_valuation_realizer (M i) V
    obtain ⟨u, -, hu⟩ := exists_valuation_realizer (is_algebraic_of_mem_adjoin_1 K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact index_precedes.index_precedes_irrefl o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, index_precedes.index_precedes_irrefl o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        index_precedes.index_precedes_irrefl o i (index_precedes.trans h' hj)) hz)), smul_mem_series_bound u (by simp [hu]) hm⟩
    have := valuation_le_of_relation (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (variable_pow_eq_sum_iff_map (e.coord i) this)
    rw [vanishing_bound_add, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : polynomial_family_relation (G'.image (e.repr · i)) := by
    by_contra hn
    refine (homogeneous_vanishing_bound_pos _ _).not_ge (ge ⊤ over_top 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => matrix_lift_vanishing_bound n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, eval_sum_smul_basis⟩ := exists_valuation_maximizer (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := exists_valuation_realizer (is_algebraic_of_mem_adjoin_1 K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← eval_sum_smul_basis, vanishing_bound_add, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ homogeneous_vanishing_bound_pos _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (index_precedes.lie_word_functional_of_graph_condition o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact smul_mem_series_bound _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (vanishing_bound_ne_zero _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem exists_compatible_residue_coordinates (h : ∀ i, EtaleSolution L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), CompatibleResidueCoordinates L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem exists_common_interpolant {J : Type} (q : J → List K) (h : ∀ j, four_term_relation Ω (q j)) (s : Finset J) : ∃ l : List K, four_term_relation Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, polynomial_family_relation Q ∧ SamePowerClasses L Ω (interpolant_of_list K l) (interpolant_of_list K (q j) + is_algebraic_of_mem_adjoin_1 K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [four_term_relation], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := interpolant_passes (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [interpolant_append, vanishing_bound_add, vanishing_bound_add, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := interpolant_passes (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [interpolant_append, vanishing_bound_add, vanishing_bound_add, s V hV, s' V hV, vanishing_bound_add, vanishing_bound_mul n n', mul_left_comm]⟩

end

theorem to_affine_spec : lift_of_valuation_and_nonresonance := by
  intro formHeight_1 h_loc_2838 h_loc_667 hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := formHeight_1 L Ω K t x ht hx B hB
  have one : ∀ (o : valuation_index_type σ) M, ProjectiveKobayashiChain L Ω o G e M → ∀ i, ∃ q : List K, four_term_relation Ω q ∧ ∀ (l : List K) (Q : Finset K), polynomial_family_relation Q →
      SamePowerClasses L Ω (interpolant_of_list K l) (interpolant_of_list K q + is_algebraic_of_mem_adjoin_1 K Q) → EtaleSolution L Ω o G e M (X + interpolant_of_list K (x :: l)) i ∧
        0 < B (exi_113 K t) (M i + (X + interpolant_of_list K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬index_precedes o i j}))
    obtain ⟨P, T, prime_measure_cutoff, coordinate_not_mem, s⟩ := h_loc_667 L Ω K t x ht hx (X - is_algebraic_of_mem_adjoin_1 K S)
    obtain ⟨q, R, h1, nR, s'⟩ := h_loc_2838 L Ω K t x ht hx K x rfl T coordinate_not_mem
    refine ⟨q, h1, fun l Q h_loc_20795 s'' => ?_⟩
    have a : EtaleSolution L Ω o G e M (X + interpolant_of_list K l) i := (vanishing_bound_of_trdeg hc i h).mul ((prime_measure_cutoff.mul nR).mul h_loc_20795) fun V hV => by
      have := s V hV
      rw [vanishing_bound_sub, vanishing_bound_sub, div_eq_div_iff (vanishing_bound_ne_zero _ V) (vanishing_bound_ne_zero _ V)] at this
      rw [vanishing_bound_add, s'' V hV, vanishing_bound_add, s' V hV, vanishing_bound_add, vanishing_bound_add, vanishing_bound_mul (prime_measure_cutoff.mul nR) h_loc_20795, vanishing_bound_mul prime_measure_cutoff nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + interpolant_of_list K (x :: l) = X + interpolant_of_list K l + is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K) := by rw [interpolant_cons]; abel
    refine ⟨a.mul (pair_one_admissible x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.polynomial_expression_bound_map_of_monomials.symm.effective_form_of_parameter_identities (effective_form_of_polynomial_relation n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using one o M hc
  choose q' h_loc_6458 h_loc_8733 using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := exists_common_interpolant (L := L) (Sum.elim q q') (by rintro (j | j); exacts [bracket_quadratic_form_le j, h_loc_6458 j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => definable_formula_exists_arrays i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => h_loc_8733 i l Q h.1 h.2
  obtain ⟨H, hH⟩ := exists_compatible_residue_coordinates fun i => (a i).1
  obtain ⟨H', h_le_7456⟩ := exists_compatible_residue_coordinates fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => singleton_relation_of_trivial_reduction (F := K) hx rfl u (by simp [h])) (h1 u), hH, h_le_7456, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem valuation_extension_compatibility_6 : valued_intermediate_field_uniqueness := by
  intro ⟨hC, _⟩ h_loc_16887 h_le_8207 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', scaled_det_eq_of_mem_span, hH, h_le_7456, hd⟩ := h_le_8207 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := h_loc_16887 L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : IsCurveFunctionField Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, hom_100 (X + interpolant_of_list K (l.map d)) V = hom_100 (X + interpolant_of_list K l) V := fun V => by
    rw [vanishing_bound_add, vanishing_bound_add]
    congr 1
    clear hS hd hH h_le_7456 scaled_det_eq_of_mem_span
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, interpolant_cons, interpolant_cons, vanishing_bound_add, vanishing_bound_add, pair_valuation_eq_max, pair_valuation_eq_max, hd' u (hl u (by simp)),
        ih fun v wed_100 => hl v (by simp [wed_100])]
      rfl
  have key : ∀ (o : valuation_index_type σ) M (H : σ → Finset (σ →₀ K)), CompatibleResidueCoordinates L Ω o G e M (X + interpolant_of_list K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (exi_113 K t) (M i + (X + interpolant_of_list K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), CompatibleResidueCoordinates L Ω o G e M (X + interpolant_of_list K (l.map d)) H₁ ∧
        ∀ i, 0 < (exists_monic_division_degree_bound Ω ((H₁ i).image (· i))).finrank_adjoin_le_card_of_galois_labels := fun o M H hH hm hd => by
    have n : ∀ i, polynomial_family_relation (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, SamePowerClasses L Ω (is_algebraic_of_mem_adjoin_1 K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + interpolant_of_list K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, valuation_sup_eq (n i), valuation_sup_eq (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, vanishing_bound_add, vanishing_bound_add (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.has_100 F (d x) (hd' x hxF) _ _ (n i).eval_ne_zero_iff_eventually).fibre
      have p := mul_pos (one_pos.trans_le (flag_rank_pos hC hx (hd' x hxF))) (hd i)
      rw [← (s i).polynomial_expression_bound_map_of_monomials.right hB, is_algebraic_of_mem_adjoin_1, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, evr_100, blm_100⟩ := key o' M' H' h_le_7456 (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, evr_100, fun i => ⟨a2 i, blm_100 i⟩⟩
  obtain ⟨v, wed_100, rfl⟩ := List.mem_map.mp hu
  exact scaled_det_eq_of_mem_span v wed_100 c (by rw [← hd' v (hl v wed_100), e0, ← IsScalarTower.algebraMap_apply])

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
