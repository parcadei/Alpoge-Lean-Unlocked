module
public import P.RelationTermSubstitution_M51548

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open Fintype (card)

namespace extension_tower_condition

theorem bounded_rename_of_le {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem exceptional_of_injective_extension {σ σ' R : Type} [CommRing R] {e : ℕ} {t : σ → R} {f : σ' → σ}
    (hf : Function.Injective f) (h : Exceptional_1 e (t ∘ f)) : Exceptional_1 e t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f hf (h'.trans (map_zero _).symm)), bounded_rename_of_le hf hb, ?_⟩
  rw [aeval_rename]
  exact h0

theorem bounded_coordinates_of_reindex {σ σ' F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} {t : σ → F} (f : σ' ≃ σ)
    (h : bounded_field_coordinates e r (t ∘ f)) : bounded_field_coordinates e r t := by
  obtain ⟨H, hH, hd, hc, h0⟩ := h
  refine ⟨rename f H, fun h' => hH (rename_injective f f.injective (h'.trans (map_zero _).symm)),
    (totalDegree_rename_le _ _).trans hd, fun α => ?_, ?_⟩
  · have hα : α = Finsupp.mapDomain f (Finsupp.mapDomain f.symm α) := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [hα, coeff_rename_mapDomain f f.injective]
    exact hc _
  · rw [eval_rename]
    exact h0

theorem intermediate_field_of_generating_families {K K' ι σ : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] [Algebra K K']
    {v : ι → K} (wed_100 : gen v = ⊤) {x : σ → K'} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (L : IntermediateField ℚ K') (h_loc_6697 : ∀ i, algebraMap K K' (v i) ∈ L) (hxL : ∀ i, x i ∈ L) : L = ⊤ := by
  have hK : ∀ f : K, algebraMap K K' f ∈ L := by
    intro f
    have hle : gen v ≤ L.comap (algebraMap K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_loc_6697 i
    exact hle (wed_100 ▸ IntermediateField.mem_top)
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin K (Set.range x)).toSubfield ≤ L.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩)
    · exact hK f
    · exact hxL i
  exact hle hy

variable (X : AnalyticLocalSection) {τ : Type} [Fintype τ] (S : RationalShadowApproximation (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [CharZero K']
  [Algebra X.K K'] (x' : S.γ ⊕ τ → K')

def extend_map_prod_id : X.ι ⊕ τ → K' := Sum.elim (algebraMap X.K K' ∘ X.w) (x' ∘ Sum.inr)

def transcendence_basis_derivations (htop : gen (Sum.elim (combined_section_coordinates X S x') (extend_map_prod_id X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (combined_section_coordinates X S x')) (shadow_coordinates X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (wed_100 : ∀ i, ∀ x ∈ gen (combined_section_coordinates X S x'), D i x = 0)
    (hd : ∀ i j, D i ((shadow_coordinates X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) : FieldWithFinitelyGeneratedSubfield where
  K := K'
  κ := gen (combined_section_coordinates X S x')
  local_field_condition_5 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  fg := by
    refine ⟨(Set.finite_range (Sum.elim (combined_section_coordinates X S x') (extend_map_prod_id X S x'))).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro y _
    have hle : gen (Sum.elim (combined_section_coordinates X S x') (extend_map_prod_id X S x')) ≤
        (IntermediateField.adjoin (gen (combined_section_coordinates X S x')) (Set.range (Sum.elim (combined_section_coordinates X S x') (extend_map_prod_id X S x')))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
    exact hle (htop ▸ IntermediateField.mem_top)
  s := S.T.card
  T := shadow_coordinates X S x' ∘ S.T.equivFin.symm
  basis := hb
  D := D
  vertical := wed_100
  dual := hd

def exists_chart_for_parameter_fiber (htop : gen (Sum.elim (combined_section_coordinates X S x') (extend_map_prod_id X S x')) = ⊤)
    (hb : IsTranscendenceBasis (gen (combined_section_coordinates X S x')) (shadow_coordinates X S x' ∘ S.T.equivFin.symm))
    (D : Fin S.T.card → Derivation ℚ K' K') (wed_100 : ∀ i, ∀ x ∈ gen (combined_section_coordinates X S x'), D i x = 0)
    (hd : ∀ i j, D i ((shadow_coordinates X S x' ∘ S.T.equivFin.symm) j) = if i = j then 1 else 0) (z' : FieldValuedPoint K' ℚ)
    (hloc : ChartedDeformationData z')
    (hmem : (∀ k, combined_section_coordinates X S x' k ∈ z'.A) ∧ (∀ l, extend_map_prod_id X S x' l ∈ z'.A) ∧
      ∀ i, (shadow_coordinates X S x' ∘ S.T.equivFin.symm) i ∈ z'.A) : AnalyticLocalSection where
  toFieldWithFinitelyGeneratedSubfield := transcendence_basis_derivations X S x' htop hb D wed_100 hd
  γ := X.γ ⊕ S.γ
  ι := X.ι ⊕ τ
  c := (combined_section_coordinates X S x' : X.γ ⊕ S.γ → K')
  w := (extend_map_prod_id X S x' : X.ι ⊕ τ → K')
  m := S.U.card
  j := fun k => Sum.inr (S.U.equivFin.symm k : S.γ)
  z := z'
  isLocal := hloc
  mem := hmem

omit [CharZero K'] in
theorem solution_coordinate_eq_constant (a : Fin X.m ↪ S.γ)
    (heq : ∀ i ∉ relation_term_substitution X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extended_variable_polynomial_1 X S a i) = 0)
    (k : Fin X.m) : x' (.inl (a k)) = algebraMap X.K K' (X.c (X.j k)) := by
  classical
  have hnot : (Sum.inl (a k) : S.γ ⊕ τ) ∉ relation_term_substitution X S a := by
    simp only [relation_term_substitution, Finset.inl_mem_disjSum, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ => ⟨k, rfl⟩
  have hch : ∀ h : ∃ k', a k' = a k, h.choose = k := fun h => a.injective h.choose_spec
  have hex : ∃ k', a k' = a k := ⟨k, rfl⟩
  have h := heq _ hnot
  simp only [extended_variable_polynomial_1, Sum.elim_inl, hex, ↓reduceDIte, hch, map_sub, aeval_X,
    Sum.elim_inr, Function.comp_apply, AnalyticLocalSection.y, sub_eq_zero] at h
  exact h

end extension_tower_condition

open extension_tower_condition in
theorem extension_tower_condition_1 : extension_tower_condition := by
  intro dual indep deriv h_arg_14123 X g e τ _ ω S c a K' _ _ _ x' z' hX hτ hS he hT ha hloc com_102 hx' heq hind htop
    szp_100 hb
  classical
  set eT := S.T.equivFin
  set log_104 := S.U.equivFin
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have hb' : IsTranscendenceBasis (gen (combined_section_coordinates X S x')) (shadow_coordinates X S x' ∘ eT.symm) := hb.comp_equiv eT.symm
  obtain ⟨D, h_loc_17076, h_le_2598⟩ := dual K' (gen (combined_section_coordinates X S x')) S.T.card _ hb'
  have h_mem_1482 : gen (Sum.elim (combined_section_coordinates X S x') (extend_map_prod_id X S x')) = ⊤ := by
    refine intermediate_field_of_generating_families hX.top htop _ ?_ ?_
    · rintro (k | l)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl l), rfl⟩
    · rintro (j | t)
      · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr j), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inr t), rfl⟩
  have h_loc_11163 : ∀ p : S.T, shadow_coordinates X S x' p ∈ z'.A ∧ z'.val (shadow_coordinates X S x' p) = t₀ p := by
    rintro ⟨i | t, hi⟩
    · exact com_102 _ (X.mem.2.2 i)
    · exact hx' (.inr t)
  have hmem : (∀ k, combined_section_coordinates X S x' k ∈ z'.A) ∧ (∀ l, extend_map_prod_id X S x' l ∈ z'.A) ∧
      ∀ i, (shadow_coordinates X S x' ∘ eT.symm) i ∈ z'.A := by
    refine ⟨?_, ?_, fun i => (h_loc_11163 _).1⟩
    · rintro (k | j)
      · exact (com_102 _ (X.mem.1 k)).1
      · exact (hx' (.inl j)).1
    · rintro (l | t)
      · exact (com_102 _ (X.mem.2.1 l)).1
      · exact (hx' (.inr t)).1
  set X' := exists_chart_for_parameter_fiber X S x' h_mem_1482 hb' D h_loc_17076 h_le_2598 z' hloc hmem
  have hfix := solution_coordinate_eq_constant X S x' a heq
  let split_variable_equiv : Fin X.m ⊕ Fin X.s → Fin X'.m ⊕ Fin X'.s :=
    Sum.map (fun k => log_104 ⟨a k, (ha k).1⟩) fun i => eT ⟨.inl i, hT i⟩
  have h_loc_23350 : Function.Injective split_variable_equiv := by
    exact Sum.map_injective.2 ⟨fun k k' h => a.injective (congrArg Subtype.val (log_104.injective h)),
      fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
  have h_loc_7960 : ∀ t, X'.y (split_variable_equiv t) = algebraMap X.K K' (X.y t) := by
    rintro (k | i)
    · show x' (.inl (log_104.symm (log_104 ⟨a k, (ha k).1⟩) : S.γ)) = _
      rw [Equiv.symm_apply_apply]
      exact hfix k
    · show shadow_coordinates X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have hsize : ∀ g₀ x, Alg_102 g₀ X.y x → Alg_102 g₀ X'.y (algebraMap X.K K' x) :=
    fun g₀ x h => h_arg_14123 g₀ g₀ _ _ X.K K' (algebraMap X.K K') split_variable_equiv X.y X'.y x h_loc_23350 h_loc_7960 le_rfl h
  have hconst : ∀ x ∈ X.κ, algebraMap X.K K' x ∈ gen (combined_section_coordinates X S x') := by
    intro x hx
    rw [hX.base] at hx
    have hle : gen X.c ≤ (gen (combined_section_coordinates X S x')).comap (algebraMap X.K K').toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨.inl k, rfl⟩
    exact hle hx
  let ε : AnalyticLocalSection.GermEmbedding X X' :=
    { j := algebraMap X.K K'
      e := ⟨fun i => eT ⟨.inl i, hT i⟩, fun i i' h => Sum.inl_injective (congrArg Subtype.val (eT.injective h))⟩
      coord := fun i => by
        show shadow_coordinates X S x' (eT.symm (eT ⟨.inl i, hT i⟩)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      const := hconst
      size := hsize
      val := com_102 }
  refine ⟨X', ε, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inr, fun t => (hx' (.inr t)).2, fun u hu hj hw => deriv X.K K' (S.γ ⊕ τ) x' htop u hj ?_⟩
    rintro (j | t)
    · exact hu (x' (.inl j)) (IntermediateField.subset_adjoin ℚ (Set.range (combined_section_coordinates X S x')) ⟨.inr j, rfl⟩)
    · exact hw t
  · have hy : X'.y = extended_coordinate_assignment X S x' ∘ Sum.map log_104.symm eT.symm := by
      funext t
      rcases t with k | i <;> rfl
    have valuation_transfer_of_weights : ∀ x, Alg_102 g X.y x → Alg_102 e X'.y (algebraMap X.K K' x) := fun x h =>
      h_arg_14123 g e _ _ K' K' (RingHom.id K') id X'.y X'.y _ Function.injective_id (fun _ => rfl) (by omega)
        (hsize g x h)
    have hnew : ∀ l, Alg_102 e X'.y (x' l) := fun l =>
      h_arg_14123 e e _ _ K' K' (RingHom.id K') (Sum.map log_104 eT) (extended_coordinate_assignment X S x') X'.y (x' l)
        (Sum.map_injective.2 ⟨log_104.injective, eT.injective⟩) (by rintro (j | p) <;> simp [hy]) le_rfl (szp_100 l)
    refine ⟨?_, rfl, h_mem_1482, ?_, ?_, ?_, ?_⟩
    · rw [hy]
      exact (indep X g τ S a K' x' hX hT (fun k => (ha k).1) heq hind).comp _
        (Sum.map_injective.2 ⟨log_104.symm.injective, eT.symm.injective⟩)
    · have h1 := hX.card_le
      have h2 := hS.1
      have h3 : S.U.card ≤ card S.γ := Finset.card_le_univ _
      have h4 : S.T.card ≤ X.s + card τ := by simpa using Finset.card_le_univ S.T
      simp only [Fintype.card_sum, Fintype.card_fin] at h1
      show card (Fin S.U.card ⊕ Fin S.T.card) + card (X.γ ⊕ S.γ) + card (X.ι ⊕ τ) + S.T.card ≤ e
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (k | j)
      · exact valuation_transfer_of_weights _ (hX.size.1 k)
      · exact hnew (.inl j)
    · rintro (l | t)
      · exact valuation_transfer_of_weights _ (hX.size.2.1 l)
      · exact hnew (.inr t)
    · intro i
      refine (?_ : ∀ p : S.T, @Alg_102 e _ K' _ X'.y (shadow_coordinates X S x' p)) (eT.symm i)
      rintro ⟨i₀ | t, hp⟩
      · exact valuation_transfer_of_weights _ (hX.size.2.2 i₀)
      · exact hnew (.inr t)
  · rintro (k | j)
    · exact .inl ⟨k, (com_102 _ (X.mem.1 k)).2⟩
    · exact .inr ⟨j, (hx' (.inl j)).2⟩
  · intro h J h_loc_732 hω
    refine ⟨?_, fun i => ?_⟩
    · rintro (l | t)
      · show ht (z'.val (algebraMap X.K K' (X.w l))) ≤ _
        rw [(com_102 _ (X.mem.2.1 l)).2]
        exact h_loc_732.1 l
      · show ht (z'.val (x' (.inr t))) ≤ _
        rw [(hx' (.inr t)).2]
        exact hω t
    · show ht (z'.val (shadow_coordinates X S x' (eT.symm i))) ≤ _
      rw [(h_loc_11163 _).2]
      generalize eT.symm i = p
      rcases p with ⟨i₀ | t, hp⟩
      · exact h_loc_732.2 i₀
      · exact hω t
  · intro e' r h_loc_9104
    have hy : z'.val ∘ X'.y = S.exists_embedding_transcendental_image c t₀ ∘ Sum.map log_104.symm eT.symm := by
      funext t
      rcases t with k | i
      · exact (hx' (.inl _)).2
      · exact (h_loc_11163 _).2
    have hT' : z'.val ∘ X'.T = (fun p : S.T => t₀ p) ∘ eT.symm := funext fun i => (h_loc_11163 _).2
    rcases h_loc_9104 with h | h
    · exact .inl (exceptional_of_injective_extension (Sum.map_injective.2 ⟨log_104.symm.injective, eT.symm.injective⟩)
        (by rw [← hy]; exact h))
    · exact .inr (bounded_coordinates_of_reindex eT.symm (by rw [← hT']; exact h))

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
