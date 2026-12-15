module

public import P.PadicComplexValuation_M15553

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteFamilies_6
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

def finite_relation_condition_1 (N v h s a : ℕ) {X : Type} (P : (X → F) → DifferentialHeightData) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (eventually_residue_span_bound : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, RationalBoxApproximation (fun p => integral_field_realization_norm_of_coords fun b => x (p, eventually_residue_span_bound b)) (σ x)) ∧ differential_height_family_condition_1 s a (exists_perm_iff_constant_on_classes σ) P

lemma integral_field_realization_bounds {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    finite_relation_condition_1 N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (IntegralFieldRealization (J := Fin (2 * N)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ eventually_residue_span_bound hI wed_100 => exists_bounded_coordinate_family_1 eventually_residue_span_bound hI hN wed_100

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → DifferentialHeightData}
  {P₂ : (X₂ → F) → DifferentialHeightData}

def plane_relation_value (σ : (PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv → F) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β))
    (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (y : FiniteRelationWitnesses G (2 ^ h + B) β × plane_map_condition L h Kv) : F :=
  exists_perm_iff_constant_on_classes σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def reindex_witness_function {W : Type} (a : FiniteRelationWitnesses G B β × W → F) (z : has_normalized_inverse_data G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def relation_witness_value {W : Type} (π : (has_normalized_inverse_data G B × Fin (β + 1) × W → F) → Equiv.Perm (has_normalized_inverse_data G B))
    (a : FiniteRelationWitnesses G B β × W → F)
    (y : FiniteRelationWitnesses G B β × W) : F := exists_perm_iff_constant_on_classes π (reindex_witness_function a) (y.1.1, y.1.2, y.2)

lemma scaled_block_condition {σ : (PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv → F) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β)}
    (H : differential_height_family_condition_1 s₁ a₁ (exists_perm_iff_constant_on_classes σ) P₁) :
    differential_height_family_condition_1 ((G + 1) * s₁) ((G + 1) * a₁) (plane_relation_value (G := G) σ) (exists_uniform_card_bound (Fin (G + 1)) P₁) := by
  refine ((H.witt_filtration_finset_prod (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(extension_depends_on_one_coordinate g y).exists_polynomial_lift_with_support _, .exists_complex_lattice_realization _]
  simp only [exists_uniform_card_bound, prod_indicator_eq_indicator_forall]
  exact indicator_congr ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma permutation_block_condition {W : Type} {π : (has_normalized_inverse_data G B × Fin (β + 1) × W → F) → Equiv.Perm (has_normalized_inverse_data G B)}
    (H : differential_height_family_condition_1 s₂ a₂ (exists_perm_iff_constant_on_classes π) P₂) : differential_height_family_condition_1 s₂ a₂ (relation_witness_value π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .exists_complex_lattice_realization _).congr fun x =>
    indicator_congr ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_relation_witness_product_le (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (FiniteRelationWitnesses G B β × plane_map_condition L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma finite_relation_composition (H₁ : finite_relation_condition_1 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : finite_relation_condition_1 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) → DifferentialHeightData,
      height_comparison (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (exists_uniform_card_bound (Fin r) (exi_114 (exists_uniform_card_bound (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, SplitLieQuotient (r ≤ ·.1.1) x.curry → Φ x = algebraic_independent_of_adjoin_eq_top (CompatibleRealComplexCoordinates x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := exists_admissible_scalar_map (I := FiniteRelationWitnesses G B β) (PrimeAdicLiftingHypotheses := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (height_comparison.reindex_bounded_family p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := card_relation_witness_product_le (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (PadicComplexValuation (2 ^ h + B) β) (plane_map_condition L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (has_normalized_inverse_data G (2 ^ h + B)) (Fin (β + 1) × plane_map_condition L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((scaled_block_condition (G := G) hσ).use ((permutation_block_condition hπ).use hL)).indep_pair_reassoc.bound_of_adjoint_spectral_condition.mono
      (by linarith)
      (by linarith [card_relation_witness_product_le (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : PermutedRelationCompatibility ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (plane_relation_value σ x).curry (toLex (u, i))) (π (reindex_witness_function (plane_relation_value σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (reindex_witness_function (plane_relation_value σ x))⟩
    exact (hΦ (relation_witness_value π (plane_relation_value σ x)) (P.spec.2 hx)).trans (indicator_congr P.spec.1)

variable {J PrimeAdicLiftingHypotheses : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses]

def relation_plane_value (f : FiniteRelationWitnesses G B β → Option J) (f' : Fin L × Fin h → Option PrimeAdicLiftingHypotheses)
    (x : J × (PrimeAdicLiftingHypotheses ⊕ Kv) ⊕ Unit → F)
    (y : FiniteRelationWitnesses G B β × plane_map_condition L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma depends_on_one_coordinate_section (f : FiniteRelationWitnesses G B β → Option J) (f' : Fin L × Fin h → Option PrimeAdicLiftingHypotheses)
    (y : FiniteRelationWitnesses G B β × plane_map_condition L h Kv) :
    depends_on_one_coordinate (relation_plane_value f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [relation_plane_value, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .exists_complex_lattice_realization _

lemma complex_coordinates_inl {f : FiniteRelationWitnesses G B β → Option J} {f' : Fin L × Fin h → Option PrimeAdicLiftingHypotheses}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (PrimeAdicLiftingHypotheses ⊕ Kv) → F) :
    algebraic_independent_of_adjoin_eq_top (CompatibleRealComplexCoordinates (relation_plane_value f f' (Sum.elim x 0)).curry) = Deduction_1 x := by
  refine indicator_congr ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [relation_plane_value, hp, hq] using H p q (by simp [relation_plane_value, hp]) (by simp [relation_plane_value, hq])
      (fun t => by simp [relation_plane_value, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [relation_plane_value, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [relation_plane_value, hi, hj, hu] using e u

lemma combine_block_bounds (H₁ : finite_relation_condition_1 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : finite_relation_condition_1 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (blo_104 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (wed_100 : card PrimeAdicLiftingHypotheses + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    height_comparison (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (Deduction_1 (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (exists_uniform_card_bound (Fin L) (exi_114 (exists_uniform_card_bound (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := finite_relation_composition H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := FiniteRelationWitnesses G B β)
    (by simpa using blo_104)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option PrimeAdicLiftingHypotheses) (β := Fin L × Fin h)
    (by simpa using wed_100)
  exact (hL.constant_coeff_eq_algebra_map (relation_plane_value (Function.partialInv e) (Function.invFun e'))
    (depends_on_one_coordinate_section _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (complex_coordinates_inl (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
