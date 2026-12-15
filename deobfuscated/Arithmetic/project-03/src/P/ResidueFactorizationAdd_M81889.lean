module
public import P.WittCoordinateRelations_M53833
public import P.IsAlgebraicOfIntermediateFieldSubset_M77988
public import P.ExistsRingHomOfTranscendence_M47138
public import P.CoeffMapZeroPreserving_M10661
public import P.IsFractionFieldImage_M58407
public import P.InvMemOfResidueNeZero_M91192

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
open Dual IsLocalRing
open scoped NNReal

section arithmetic_scheme_data
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem projector_eq_residue_1 {x : Φ} (h : w x ≤ 1) : prime_local_projector w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem local_projector_eq_zero {x : Φ} (h : ¬w x ≤ 1) : prime_local_projector w x = 0 := dif_neg h

private theorem residue_eq_zero_of_lt_one {x : Φ} (h : w x ≤ 1) : prime_local_projector w x = 0 ↔ w x < 1 := by
  rw [projector_eq_residue_1 w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem residue_mul_eq_zero : prime_local_projector w 0 = 0 := (residue_eq_zero_of_lt_one w (by simp)).2 (by simp)

private theorem prime_local_projector_one : prime_local_projector w 1 = 1 := by
  rw [projector_eq_residue_1 w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem residue_factorization_add {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w (x + y) = prime_local_projector w x + prime_local_projector w y := by
  rw [projector_eq_residue_1 w hx, projector_eq_residue_1 w hy, projector_eq_residue_1 w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem reduction_mul_of_le_one {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w (x * y) = prime_local_projector w x * prime_local_projector w y := by
  rw [projector_eq_residue_1 w hx, projector_eq_residue_1 w hy, projector_eq_residue_1 w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem residue_factor_neg {x : Φ} (hx : w x ≤ 1) : prime_local_projector w (-x) = -prime_local_projector w x := by
  rw [projector_eq_residue_1 w hx, projector_eq_residue_1 w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem congruent_iff_sub_mem_valuation_subgroups {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    prime_local_projector w x = prime_local_projector w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← residue_eq_zero_of_lt_one w hxy, sub_eq_add_neg, residue_factorization_add w hx (by rwa [Valuation.map_neg]), residue_factor_neg w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem residue_mem_generated_subfield {S : Set Φ} {x : Φ} (hx : x ∈ S) : prime_local_projector w x ∈ residue_subfield w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [local_projector_eq_zero w h]
    exact zero_mem _

end arithmetic_scheme_data

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def valuation_subring_hom : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (valuation_subring_hom v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : valuation_subring_hom v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def residue_field_map : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (valuation_subring_hom v w l hl)

private theorem induced_map_projector (x : F) : residue_field_map v w l hl (prime_local_projector v x) = prime_local_projector w (l x) := by
  by_cases h : v x ≤ 1
  · rw [projector_eq_residue_1 v h, projector_eq_residue_1 w (show w (l x) ≤ 1 by rw [hl]; exact h), residue_field_map,
      ResidueField.map_residue]
    rfl
  · rw [local_projector_eq_zero v h, local_projector_eq_zero w (by rwa [hl]), map_zero]

end Map

theorem ring_condition_of_valued_basis (h_loc_84 : has_valued_transcendence_basis) : additive_valuation_condition := by
  intro facts hPL hFG local_measure_eq hne_107 h_loc_24323 hLP F Φ _ _ _ _ a b c s w g hab hw hme_109 h_arg_12367 h_arg_6548 exists_bounded_lattice_generators_1
  classical
  obtain ⟨Adj_100, h_le_4924⟩ := h_arg_12367
  obtain ⟨relation_witness_compatible, hme_102⟩ := h_arg_6548
  have h_le_7532 : ∀ j, w (a (Adj_100 j)) ≤ 1 := fun j => h_le_4924.frame.mem j
  have h_le_6305 : ∀ j, w (c (relation_witness_compatible j)) ≤ 1 := fun j => hme_102.frame.mem j
  set K := residue_subfield w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (prime_local_projector w ∘ a ∘ Adj_100) :=
    (valuation_norm_condition_holds_1 F Φ b w g (a ∘ Adj_100) h_le_7532).mp ((local_measure_eq F F Φ a b s w hw hme_109).2.1 g Adj_100 h_le_4924.pow_dvd_of_mem_sup_span)
  have h_linIndep_45 : ¬AlgebraicIndependent K (prime_local_projector w ∘ c ∘ relation_witness_compatible) := fun h =>
    exists_bounded_lattice_generators_1 (hFG F F Φ c b s w hw g relation_witness_compatible ⟨relation_witness_compatible, hme_102⟩ ((valuation_norm_condition_holds_1 F Φ b w g (c ∘ relation_witness_compatible) h_le_6305).mpr h))
  obtain ⟨κ', i, h_arg_8311, h_arg_561, hclosed, trace_bound_of_entry_bounds⟩ := field_polynomial_relation _ K g _ _ hind h_linIndep_45
  have h_mem_1022 : ∀ f, w (c f) ≤ 1 → prime_local_projector w (c f) ∈ κ' := fun f hf =>
    hclosed _ (is_algebraic_of_intermediate_field_subset (Subfield.closure_le.mpr h_arg_561) (h_loc_84 F Φ c s w g relation_witness_compatible hme_102 f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    valuation_extension_criterion_5 facts.dual_valuation_polynomial facts.dual_analytic_derivative_bound Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := residue_field_map w w₀ (l : Φ →+* Ω) hl' with h_arg_9025
  have hθ : ∀ x, θ (prime_local_projector w x) = prime_local_projector w₀ (l x) := induced_map_projector w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_loc_3444 : Transcendental (residue_subfield w₀ (Set.range (l : Φ →+* Ω))) (prime_local_projector w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((valuation_norm_condition_holds_1 Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have h_le_4756 : θ.fieldRange ≤ residue_subfield w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = prime_local_projector w x := (projector_eq_residue_1 w x.2).symm
    rw [hx, hθ]
    exact residue_mem_generated_subfield w₀ ⟨(x : Φ), rfl⟩
  have h_loc_7881 : Transcendental θ.fieldRange (prime_local_projector w₀ S) := fun h => h_loc_3444 (is_algebraic_of_intermediate_field_subset h_le_4756 h)
  haveI := hres
  obtain ⟨ι, h_arg_5628, h_loc_1576⟩ := transcendence_basis_criterion _ _ κ' (prime_local_projector w (a (Adj_100 i))) θ (prime_local_projector w₀ S) trace_bound_of_entry_bounds h_loc_7881
  have h_mem_2243 : ∀ x, prime_local_projector w x ∈ κ' → ι (prime_local_projector w x) = prime_local_projector w₀ (l x) := fun x hx => by
    rw [h_arg_5628 _ hx, hθ]
  have h_ne_zero_569 : ∀ e, ι (prime_local_projector w (b e)) = prime_local_projector w₀ (l (b e)) := fun e =>
    h_mem_2243 _ (h_arg_8311 (residue_mem_generated_subfield w ⟨e, rfl⟩))
  let ιF : (map_of_equiv_add_smul w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (valuation_subring_hom (map_of_equiv_add_smul w a) w (a : F →+* Φ) fun _ => rfl))
  have h_iff_13 : ∀ x : (map_of_equiv_add_smul w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have h_loc_15719 : ∀ x : (map_of_equiv_add_smul w a).valuationSubring, ιF x = ι (prime_local_projector w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [projector_eq_residue_1 w (h_iff_13 x)]
    rfl
  obtain ⟨a', h_arg_10783, h_arg_10298⟩ := hLP F s (map_of_equiv_add_smul w a) g Ω w₀ ιF ⟨Adj_100, h_le_4924⟩ hw₀
    (fun x => by rw [h_loc_15719, map_eq_zero_iff ι ι.injective]; exact residue_eq_zero_of_lt_one w (h_iff_13 x))
    (fun q h h' => by
      rw [h_loc_15719]
      show ι (prime_local_projector w (a (algebraMap base_field F q))) = _
      rw [a.commutes, ← b.commutes, h_ne_zero_569, b.commutes, l.commutes,
        projector_eq_residue_1 w₀ (h' : w₀ (algebraMap base_field Ω q) ≤ 1)])
  have h_loc_24271 : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun h_arg_10783 x
  have h_le_970 : ∀ x, w (a x) ≤ 1 → prime_local_projector w₀ (a' x) = ι (prime_local_projector w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [h_loc_24271]; exact hx
    rw [projector_eq_residue_1 w₀ hx', ← h_arg_10298 x hx hx']
    exact h_loc_15719 ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[base_field] Ω) : F →+* Ω)
  have h_le_5066 : K ≤ (residue_subfield w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (prime_local_projector w (b e)) ∈ residue_subfield w₀ (Set.range lb)
    rw [h_ne_zero_569]
    exact residue_mem_generated_subfield w₀ ⟨e, rfl⟩)
  have h_ne_zero_1086 : residue_subfield w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨prime_local_projector w (b e), residue_mem_generated_subfield w ⟨e, rfl⟩, h_ne_zero_569 e⟩)
  let complex_function_space : K →+* residue_subfield w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, h_le_5066 k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective complex_function_space := fun y => by
    obtain ⟨k, hk, h_loc_646⟩ := h_ne_zero_1086 y.2
    exact ⟨⟨k, hk⟩, Subtype.ext h_loc_646⟩
  have h_loc_5683 : prime_local_projector w₀ ∘ a' ∘ Adj_100 = ι ∘ (prime_local_projector w ∘ a ∘ Adj_100) := funext fun j => h_le_970 _ (h_le_7532 j)
  have h_loc_24490 : valued_embedding_condition (l.comp b) w₀ (a' ∘ Adj_100) := by
    refine (valuation_norm_condition_holds_1 F Ω lb w₀ g (a' ∘ Adj_100) (fun j => (h_loc_24271 _).trans_le (h_le_7532 j))).mpr ?_
    rw [h_loc_5683]
    exact hind.ringHom_of_comp_eq complex_function_space ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have h_loc_7704 : valuation_extension_compatible_1 s g (map_of_equiv_add_smul w₀ a') := by rw [h_arg_10783]; exact ⟨Adj_100, h_le_4924⟩
  have h_loc_23269 : IndependentTriple s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g Adj_100 h_loc_7704 h_loc_24490
  have hdisj : compatible_field_embeddings a' (l.comp b) := (local_measure_eq F F Ω a' (l.comp b) s w₀ hw₀ h_loc_23269).2.2 g h_loc_7704
  obtain ⟨l', hl'a, h_arg_5025⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun h_arg_5025 x
  have hw' : valuation_compatible s (map_of_equiv_add_smul w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have h_loc_22531 : IndependentTriple s (map_of_equiv_add_smul w₀ l') a b := by
    intro n x hx e
    have h1 := h_loc_23269 n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have h_loc_19583 : map_of_equiv_add_smul w₀ l' = w := h_loc_24323 F F Φ a b s w hw g (map_of_equiv_add_smul w₀ l') hw' hab ⟨Adj_100, h_le_4924⟩ hme_109 h_loc_22531
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact h_loc_24271 x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have h_loc_12677 : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun h_loc_19583 y
  obtain ⟨hfr, -⟩ := hne_107 F F Φ a b s w hw g hab ⟨Adj_100, h_le_4924⟩ hme_109
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ prime_local_projector w₀ (l' y) = ι (prime_local_projector w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact h_le_970 x hx⟩
      · exact ⟨hx, by rw [hlb, h_ne_zero_569]⟩
    | zero => exact ⟨by simp, by rw [map_zero, residue_mul_eq_zero w₀, residue_mul_eq_zero w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, prime_local_projector_one w₀, prime_local_projector_one w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, residue_factorization_add w₀ ((h_loc_12677 y).trans_le hy.1) ((h_loc_12677 z).trans_le hz.1), residue_factorization_add w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, residue_factor_neg w₀ ((h_loc_12677 y).trans_le hy.1), residue_factor_neg w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, reduction_mul_of_le_one w₀ ((h_loc_12677 y).trans_le hy.1) ((h_loc_12677 z).trans_le hz.1), reduction_mul_of_le_one w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → prime_local_projector w₀ (l' y) = ι (prime_local_projector w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, exists_normalized_moment_derivative, h_loc_14963⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have h_ne_zero_1276 : ι (prime_local_projector w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, residue_eq_zero_of_lt_one w hd'.1, exists_normalized_moment_derivative]
      exact lt_irrefl 1
    have h1 : prime_local_projector w₀ (l' y) * ι (prime_local_projector w d) = ι (prime_local_projector w y) * ι (prime_local_projector w d) := by
      calc prime_local_projector w₀ (l' y) * ι (prime_local_projector w d) = prime_local_projector w₀ (l' y) * prime_local_projector w₀ (l' d) := by rw [hd'.2]
        _ = prime_local_projector w₀ (l' (y * d)) := by
          rw [map_mul, reduction_mul_of_le_one w₀ ((h_loc_12677 y).trans_le hy) ((h_loc_12677 d).trans_le hd'.1)]
        _ = ι (prime_local_projector w (y * d)) := by rw [h_loc_14963]; exact hn'.2
        _ = ι (prime_local_projector w y) * ι (prime_local_projector w d) := by rw [reduction_mul_of_le_one w hy hd'.1, map_mul]
    exact mul_right_cancel₀ h_ne_zero_1276 h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← congruent_iff_sub_mem_valuation_subgroups w₀ ((h_loc_12677 _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, h_mem_2243 _ (h_mem_1022 f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, h_loc_19583, h_arg_5025, hcong, Adj_100 i, ?_⟩
  refine (valuation_norm_condition_holds_1 F Ω ((l.comp a : F →ₐ[base_field] Ω) : F →+* Ω) w₀ 1 ![l' (a (Adj_100 i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (h_loc_12677 _).trans_le (h_le_7532 i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (prime_local_projector w₀ (l' (a (Adj_100 i))))
  rw [hint _ (h_le_7532 i), h_loc_1576]
  exact fun h => h_loc_3444 (is_algebraic_of_intermediate_field_subset
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison

namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

public theorem polynomial_valuation_ring_property : additive_valuation_condition := SemilinearNormComparison.ring_condition_of_valued_basis SemilinearNormComparison.exists_valued_transcendence_basis

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
