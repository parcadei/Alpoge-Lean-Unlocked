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
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (eventually_residue_span_bound : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, RationalBoxApproximation (fun p => integral_field_realization_norm_of_coords fun b => x (p, eventually_residue_span_bound b)) (σ x)) ∧ differential_height_family_condition_1 s a (exists_perm_iff_constant_on_classes σ) P

lemma integral_field_realization_bounds {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    finite_relation_condition_1 N v h (N * (5 * (h + τ) + 3)) (N * τ) (IntegralFieldRealization (J := Fin (2 * N)) (PrimeAdicLiftingHypotheses := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ eventually_residue_span_bound hI wed_100 => exists_bounded_coordinate_family_1 eventually_residue_span_bound hI hN wed_100

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → DifferentialHeightData} {P₂ : (X₂ → F) → DifferentialHeightData}

def plane_relation_value (σ : (PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv → F) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β))
    (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) (y : FiniteRelationWitnesses G (2 ^ h + B) β × plane_map_condition L h Kv) : F :=
  exists_perm_iff_constant_on_classes σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def reindex_witness_function {W : Type} (a : FiniteRelationWitnesses G B β × W → F) (z : has_normalized_inverse_data G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def relation_witness_value {W : Type} (π : (has_normalized_inverse_data G B × Fin (β + 1) × W → F) → Equiv.Perm (has_normalized_inverse_data G B)) (a : FiniteRelationWitnesses G B β × W → F)
    (y : FiniteRelationWitnesses G B β × W) : F := exists_perm_iff_constant_on_classes π (reindex_witness_function a) (y.1.1, y.1.2, y.2)

lemma scaled_block_condition {σ : (PadicComplexValuation (2 ^ h + B) β × plane_map_condition L h Kv → F) → Equiv.Perm (PadicComplexValuation (2 ^ h + B) β)}
    (H : differential_height_family_condition_1 s₁ a₁ (exists_perm_iff_constant_on_classes σ) P₁) :
    differential_height_family_condition_1 ((G + 1) * s₁) ((G + 1) * a₁) (plane_relation_value (G := G) σ) (exists_uniform_card_bound (Fin (G + 1)) P₁) := by
  refine (((height_comparison.witt_filtration_finset_prod (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : FiniteRelationWitnesses G B β × plane_map_condition L h Kv ⊕ FiniteRelationWitnesses G (2 ^ h + B) β × plane_map_condition L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(extension_depends_on_one_coordinate g i).exists_polynomial_lift_with_support Sum.inl, .exists_complex_lattice_realization _]
  · simp only [exists_uniform_card_bound, prod_indicator_eq_indicator_forall, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact indicator_congr ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma permutation_block_condition {W : Type} {π : (has_normalized_inverse_data G B × Fin (β + 1) × W → F) → Equiv.Perm (has_normalized_inverse_data G B)}
    (H : differential_height_family_condition_1 s₂ a₂ (exists_perm_iff_constant_on_classes π) P₂) : differential_height_family_condition_1 s₂ a₂ (relation_witness_value π) P₂ := by
  refine (height_comparison.comp H (fun (x : FiniteRelationWitnesses G B β × W ⊕ FiniteRelationWitnesses G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .exists_complex_lattice_realization _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact indicator_congr ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma card_relation_witness_product_le (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (FiniteRelationWitnesses G B β × plane_map_condition L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma finite_relation_composition (H₁ : finite_relation_condition_1 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : finite_relation_condition_1 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (FiniteRelationWitnesses G B β × plane_map_condition L h Kv → F) → DifferentialHeightData,
      height_comparison (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (exists_uniform_card_bound (Fin r) (exi_114 (exists_uniform_card_bound (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, SplitLieQuotient (r ≤ ·.1.1) x.curry → Φ x = algebraic_independent_of_adjoin_eq_top (CompatibleRealComplexCoordinates x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := exists_admissible_scalar_map (I := FiniteRelationWitnesses G B β) (PrimeAdicLiftingHypotheses := Fin L × Fin h) (Kv := Kv)
    have := card_relation_witness_product_le (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (FiniteRelationWitnesses G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (FiniteRelationWitnesses G B β × plane_map_condition L h Kv) := by
      rw [Fintype.card_prod (FiniteRelationWitnesses G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (height_comparison.reindex_bounded_family h1 h2 fun _ => by simp [exists_uniform_card_bound]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, ist_101, ite_101⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (PadicComplexValuation (2 ^ h + B) β) (plane_map_condition L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (has_normalized_inverse_data G (2 ^ h + B)) (Fin (β + 1) × plane_map_condition L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := card_relation_witness_product_le (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((scaled_block_condition s2).use ((permutation_block_condition p2).use ist_101)).indep_pair_reassoc.bound_of_adjoint_spectral_condition.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : PermutedRelationCompatibility ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => plane_relation_value σ x (toLex (u, i), t))
        (π (reindex_witness_function (plane_relation_value σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (reindex_witness_function (plane_relation_value σ x))⟩
    exact (ite_101 (relation_witness_value π (plane_relation_value σ x)) (P.spec.2 hx)).trans (indicator_congr P.spec.1)

variable {J PrimeAdicLiftingHypotheses : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses]

def relation_plane_value (f : FiniteRelationWitnesses G B β → Option J) (f' : Fin L × Fin h → Option PrimeAdicLiftingHypotheses) (x : J × (PrimeAdicLiftingHypotheses ⊕ Kv) ⊕ Unit → F)
    (y : FiniteRelationWitnesses G B β × plane_map_condition L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma depends_on_one_coordinate_section (f : FiniteRelationWitnesses G B β → Option J) (f' : Fin L × Fin h → Option PrimeAdicLiftingHypotheses) (y : FiniteRelationWitnesses G B β × plane_map_condition L h Kv) :
    depends_on_one_coordinate (relation_plane_value f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold relation_plane_value
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .exists_complex_lattice_realization _]
  exacts [.const _, .exists_complex_lattice_realization _]

lemma complex_coordinates_inl {f : FiniteRelationWitnesses G B β → Option J} {f' : Fin L × Fin h → Option PrimeAdicLiftingHypotheses} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (PrimeAdicLiftingHypotheses ⊕ Kv) → F) : algebraic_independent_of_adjoin_eq_top (CompatibleRealComplexCoordinates (relation_plane_value f f' (Sum.elim x 0)).curry) = Deduction_1 x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine indicator_congr ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, relation_plane_value, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, relation_plane_value]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma combine_block_bounds (H₁ : finite_relation_condition_1 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : finite_relation_condition_1 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (blo_104 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (wed_100 : card PrimeAdicLiftingHypotheses + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    height_comparison (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (Deduction_1 (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (exists_uniform_card_bound (Fin L) (exi_114 (exists_uniform_card_bound (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, ist_101, ite_101⟩ := finite_relation_composition (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := FiniteRelationWitnesses G B β) (by simpa using blo_104)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option PrimeAdicLiftingHypotheses) (β := Fin L × Fin h) (by simpa using wed_100)
  refine (ist_101.constant_coeff_eq_algebra_map _ (depends_on_one_coordinate_section (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [ite_101 _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (complex_coordinates_inl (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
