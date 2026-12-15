module
public import P.ExistsEmbeddingTensorRetraction_M93004
public import P.SpecializationComparison_M44924
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open MvPolynomial Module AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def value_1 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def enumerated_generator (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := value_1 W (T₀.equivFin.symm s)

private theorem indexed_value_eq_enumerated_generator (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    exists_embedding_tensor_retraction W (height_index_map T₀ s) = enumerated_generator W T₀ s :=
  Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family, height_index_map, enumerated_generator, value_1, indexed_coordinate, h0 (T₀.equivFin.symm s)])

private theorem algebraic_independent_enumerated_generator (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (enumerated_generator W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem adjoin_range_values_eq_top (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (value_1 W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (value_1 W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', h_loc_20426⟩ := hz
  exact (Subtype.ext h_loc_20426 : z' = z) ▸ hz'

private theorem is_algebraic_over_generated_algebra (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (enumerated_generator W T₀))) (value_1 W i) := by
  have h_inj_21 := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have twice_const_le : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [h_inj_21.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (value_1 W i) (enumerated_generator W T₀) := by
    intro h
    refine twice_const_le ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(algebraic_independent_enumerated_generator W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem is_transcendence_basis_enumerated_generator (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (enumerated_generator W T₀) := by
  refine (algebraic_independent_enumerated_generator W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (enumerated_generator W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (value_1 W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (value_1 W)) ≤
        (IntermediateField.adjoin K (Set.range (value_1 W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [adjoin_range_values_eq_top] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (value_1 W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_over_generated_algebra W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem exists_integral_trace_denominator (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ aev_100 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      GeometricAuxiliaryHypotheses.admissible_multi_index (pair_of_derivation_basis W aev_100) (height_index_map T₀) := by
  classical
  obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (C := gen W) (K := gen W)
    (is_transcendence_basis_enumerated_generator W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (indexed_value_eq_enumerated_generator W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : Alg_102 g y 1 := by
  have hL := bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded_1 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem place_aeval (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem alg_of_size_enumerated (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (exists_homogeneous_specialization : m ≤ g) (i : ι)
    (h : Alg_102 m (fun t : T₀ => W t) (W i)) : Alg_102 g (enumerated_generator W T₀) (value_1 W i) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_ne_zero_173 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (bombieri_lang_height_conjecture_holds_1 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 exists_homogeneous_specialization
      ((bombieri_lang_height_conjecture_holds_1 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _)
  · apply Subtype.val_injective
    rw [aeval_rename, place_aeval]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [enumerated_generator, value_1]

private theorem alg_of_size_embedding (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (exists_homogeneous_specialization : m ≤ g) (hg : 2 ≤ g)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    Alg_102 g (enumerated_generator W T₀) (exists_embedding_tensor_retraction W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : exists_embedding_tensor_retraction W 0 = 1 := Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family])
    rw [h1]
    exact alg_103 _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : exists_embedding_tensor_retraction W b.succ = 1 := Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, hi])
      rw [h1]
      exact alg_103 _ hg
    · have h1 : exists_embedding_tensor_retraction W b.succ = value_1 W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, hi, value_1])
      rw [h1]
      exact alg_of_size_enumerated W T₀ exists_homogeneous_specialization _ (log_height_le_of_size_bound _)

theorem derivation_independence_bound {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (W : ι → C) (T₀ : Finset ι)
    (aev_100 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => W t) (W i)) :
    height_index_condition (G m) (pair_of_derivation_basis W aev_100) (height_index_map T₀) := by
  have hx : (pair_of_derivation_basis W aev_100).x ∘ height_index_map T₀ = enumerated_generator W T₀ :=
    funext (indexed_value_eq_enumerated_generator W T₀ fun t => hind.ne_zero t)
  have h_le_6811 : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ algebraic_independent_enumerated_generator W T₀ hind,
    fun b => hx ▸ alg_of_size_embedding W T₀ h_le_6811 (by omega) log_height_le_of_size_bound b, fun _ => ?_⟩
  show Bounded_1 (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (bombieri_lang_height_conjecture_holds_1 (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
