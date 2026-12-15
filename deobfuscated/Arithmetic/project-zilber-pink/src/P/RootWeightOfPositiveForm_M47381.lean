module
public import P.EvalSumElimEqAlgebraMapMul_M64718

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteConfigurations_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G polar_bilinear_form NormalizedWeightCoordinates L Y X : Type} [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def permutation_statistic_condition (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (exi_102 fl v p.1, p.2)) : ℤ)

lemma constant_family_iteration {Λ : Type} {M : ℕ} {ite_101 : DecidableEq H} {ite_102 : Fintype (H × G)}
    {fou_104 : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @marked_label_condition_1 H (H × G) _ ite_101 ite_102 fou_104 (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (norm_bound_of_generated_degree : (L → F) → Λ) : permutation_statistic_condition Y fl (fun y v => norm_bound_of_generated_degree fun l => y (v, l)) t := by
  obtain rfl : ite_102 = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have split_variable_equiv : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (norm_bound_of_generated_degree l) fun p => split_variable_equiv fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => split_variable_equiv)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show split_variable_equiv _ = split_variable_equiv _
  congr 2; funext q
  by_cases ha : a = v
  · simp [exi_102, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [exi_102, ha]

lemma mono_factor_coordinate (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : DifferentialHeightData) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma exponent_eq_zero_of_prod_ne_zero (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : DifferentialHeightData) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def root_weight_of_positive_form (p : Prop) : SignType := if p then 1 else 0
lemma root_weight_zero_identity (j : ℕ) (p : Prop) : mono j (root_weight_of_positive_form p, 0) = algebraic_independent_of_adjoin_eq_top p := by
  rw [exponent_eq_zero_of_prod_ne_zero, root_weight_of_positive_form, algebraic_independent_of_adjoin_eq_top]; split_ifs <;> simp
lemma predicate_extend {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

variable (B : FilteredNilpotentGenerators X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def root_certificate_type_d (u : (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encard_le_of_finset_card_le nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (root_weight_of_positive_form (I (toX fun p => u (.inr p))), 0) fun d => B.filtered_sign_index lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def signed_coordinate_weight_2 (v : H) (u : (BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (encard_le_of_finset_card_le nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (root_weight_of_positive_form (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma abs_interval_coordinate_le {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(root_certificate_type_d lo hi B I toX nm u).2| ≤ D := by
  unfold root_certificate_type_d; split_ifs
  · refine predicate_extend (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [FilteredNilpotentGenerators.filtered_sign_index] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma abs_height_coordinate_le {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(signed_coordinate_weight_2 B nm v₀ A v u).2| ≤ D := by
  refine predicate_extend (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
  · simp

def signed_function_value (j : ℕ) : DifferentialHeightFunctional H G NormalizedWeightCoordinates L Y where
  converges_adically u := mono j (root_certificate_type_d lo hi B I toX nm u)
  lift_residue_array v u := mono j (signed_coordinate_weight_2 B nm v₀ A v u)
  good c y h := by simp [root_certificate_type_d, h, exponent_eq_zero_of_prod_ne_zero]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (exi_102 fl v p.1, p.2)) : ℤ))

include hA in
lemma signed_term_eq (j : ℕ) (st : AnalyticParametrization J z) (y : H × L → F) :
    ∑ u, (signed_function_value lo hi B I toX nm v₀ A j).eval_sum_elim_eq_algebra_map_mul fl (encard_le_of_finset_card_le nm st) y u = B.term lo hi j I (toX y) st := by
  have hinj := encard_le_of_unique_relation nm
  rcases st with i | o
  · have hf : ¬ encard_le_of_finset_card_le nm (.inl i) fail = 1 := by rw [left_weight_one_iff_unimodular]; simp [exists_unimodular_of_eval_independent]
    simp only [DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul, signed_function_value, root_certificate_type_d, signed_coordinate_weight_2, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [exponent_eq_zero_of_prod_ne_zero]
    simp_rw [mono_factor_coordinate _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ wed_100 => by simp [wed_100, exponent_eq_zero_of_prod_ne_zero]) (by simp)]
    simp [FilteredNilpotentGenerators.term, ← Finset.sum_mul, hA]
  · have hf : encard_le_of_finset_card_le nm (.inr o) fail = 1 := by rw [left_weight_one_iff_unimodular]; simp [exists_unimodular_of_eval_independent]
    simp only [DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul, signed_function_value, root_certificate_type_d, signed_coordinate_weight_2, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, root_weight_zero_identity]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (algebraic_independent_of_adjoin_eq_top (∀ p : (Bool × G) × Y, u (exi_102 fl v p.1, p.2) = 0) : DifferentialHeightData) = 1 := by
      simp_rw [prod_indicator_eq_indicator_forall]
      rw [sum_indicator_eq_indicator (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, indicator_true]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact root_weight_zero_identity _ _
    · rfl

lemma signed_term_eq_zero (j : ℕ) {c : BoundedLieFiltration ⊕ NormalizedWeightCoordinates → F} (hc : ¬ ∃ st, encard_le_of_finset_card_le nm st = c) (y : H × L → F) :
    ∑ u, (signed_function_value lo hi B I toX nm v₀ A j).eval_sum_elim_eq_algebra_map_mul fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [DifferentialHeightFunctional.eval_sum_elim_eq_algebra_map_mul, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [signed_function_value, signed_coordinate_weight_2, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, exponent_eq_zero_of_prod_ne_zero]; simp

include hA in
lemma signed_sum_eq (j : ℕ) (s : finite_support_data) (x : polar_bilinear_form → H × L → F) :
    (signed_function_value lo hi B I toX nm v₀ A j).operator_family_lipschitz_bound fl κ s x = B.exists_eventual_affine_exponent lo hi j κ I (fun b => toX (x b)) s := by
  rw [DifferentialHeightFunctional.operator_family_lipschitz_bound, weighted_coefficient_independence nm s _ fun b c hc => signed_term_eq_zero (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => signed_term_eq (hA := hA) ..)

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
