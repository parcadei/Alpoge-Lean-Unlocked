module

public import P.ExistsUniformTraceBound_M08877

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma valuation_mul_le_of_le_one_1 (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_le_pow_mul_of_le_pow_2 (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma le_mul_pow_zero (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_mul_pow_add (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma exists_uniform_correspondence_bound_1 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_mul_pow_add h h'
lemma add_le_scaled_power [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (normalized_inverse_data_add_1 le_rfl le_rfl))
lemma le_mul_pow_of_le_exponent [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (padic_matrix_norm_le_one h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact valuation_mul_le_of_le_one_1 (by omega)
  | ((with_reducible apply normalized_inverse_data_add_1) <;> pb) | ((with_reducible apply int_cast_matrix_mul) <;> pb) | ((with_reducible apply pow_le_pow_mul_of_le_pow_2); pb))
syntax "h_ne_zero_16" : tactic
macro_rules | `(tactic| h_ne_zero_16) => `(tactic| first
  | with_reducible assumption | exact le_mul_pow_zero (by omega) | ((with_reducible apply add_le_scaled_power) <;> h_ne_zero_16)
  | ((with_reducible apply mul_le_mul_pow_add); (case h' => pb); h_ne_zero_16) | ((with_reducible apply exists_uniform_correspondence_bound_1); (case h' => pb); h_ne_zero_16))
macro "nb" : tactic => `(tactic| (apply le_mul_pow_of_le_exponent; (case h => h_ne_zero_16); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma Mie_100.le {g g' : (ι → F) → κ → F} (h : Mie_100 s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : Mie_100 s' g' := by
  rw [funext e]; exact growth_le_of_power_bound h hs
lemma Mie_100.exists_polynomial_lift_with_support {g : (ι → F) → κ → F} (h : Mie_100 s g) (r : ι → R) : Mie_100 s fun x => g fun i => x (r i) :=
  joint_weight_filtration_reindex h (Sum.map r id)
lemma Mie_100.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : Mie_100 s g) (h' : Mie_100 s' f) :
    Mie_100 (card κ + (s + s')) fun x => f (g x) :=
  Mie_100.use (h.exists_polynomial_lift_with_support (R := ι ⊕ R) .inl)
    (joint_weight_filtration_reindex h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma Mie_100.wei_100 [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, Mie_100 s (g j)) :
    Mie_100 (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  joint_weight_filtration_congr (joint_weight_filtration_forall fun j => joint_weight_filtration_reindex (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma Mie_100.lie_100 [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, Mie_100 s fun x (_ : Unit) => g x k) :
    Mie_100 (card κ * s) g :=
  joint_weight_filtration_congr (joint_weight_filtration_forall fun k => joint_weight_filtration_reindex (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma Mie_100.lie_101 [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    Mie_100 (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  growth_le_of_power_bound (joint_weight_filtration_reindex (admissible_scalar_image (κ ⊕ Unit) fun y => algebraic_independent_of_adjoin_eq_top ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma Mie_100.lie_word_functional_of_card_bound {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : Mie_100 (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => lie_word_functional_of_card_bound (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  joint_weight_filtration_congr (equivariant_level_comparison_1 _ J V σ n _ _ _ h (fun j => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (act j))) (fun j k => depends_on_one_coordinate.exists_complex_lattice_realization (.inl (val j k)))
    fun i k => depends_on_one_coordinate.exists_complex_lattice_realization (.inr (i, k))) fun x => by simp [funext_iff]

lemma bou_103.complexity_select_option {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : bou_103 m S ν)
    (h' : ∀ i, bou_103 m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    Mie_100 ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_forall (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', exists_weight_space_decomposition, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : bou_103 m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        joint_weight_filtration_congr joint_weight_filtration_one fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', exists_weight_space_decomposition, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h' i
      exact ⟨I', _, μ', fun u => some (exists_weight_space_decomposition u), shifted_commutator_sandwich_eq_zero, fun ω => congrArg some (mul_106 ω), ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  have := Mie_100.use (h3.exists_polynomial_lift_with_support (R := R ⊕ Unit) .inl)
    (Mie_100.use (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_polynomial_lift_with_support fun i => .inl (.inl i))
    (joint_weight_filtration_reindex (admissible_scalar_image ((Unit ⊕ I) ⊕ I') fun y => algebraic_independent_of_adjoin_eq_top (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (exists_weight_space_decomposition fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine joint_weight_filtration_congr (growth_le_of_power_bound this ?_) fun x => by simp only [h2, mul_106]; rfl
  have := Nat.mul_le_mul (ana_101 h1) (ana_101 shifted_commutator_sandwich_eq_zero)
  simp [pow_add, mul_assoc, sq]; omega

def height_bound_of_cm_count {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ exi_111 S j = i then some h.choose else none
lemma functional_apply_eq_option_elim {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    lie_word_functional_of_card_bound S v i = (height_bound_of_cm_count S i).elim 0 v := by unfold lie_word_functional_of_card_bound height_bound_of_cm_count; split_ifs <;> rfl
lemma lookup_eq_some_iff_1 {J : Type} [Fintype J] {S : J → Prop} {i j} : height_bound_of_cm_count S i = some j ↔ S j ∧ exi_111 S j = i := by
  unfold height_bound_of_cm_count; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (index_eq_of_minor_eq h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma exists_option_function_embedding {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_option_eq_of_unique_preimage {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → DifferentialHeightData)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma prod_filter_eq_of_bijection {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → DifferentialHeightData} {g : B → DifferentialHeightData} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, algebraic_independent_of_adjoin_eq_top (p a) * f a = ∑ b, algebraic_independent_of_adjoin_eq_top (q b) * g b := by
  simp only [indep_congr_1, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def common_zero_iff_of_span_eq {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma index_eq_none_iff {J : Type} [Fintype J] {S : J → Prop} {i} : height_bound_of_cm_count S i = none ↔ common_zero_iff_of_span_eq S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := exists_index_of_rank_lt_card hi; h j (lookup_eq_some_iff_1.2 a),
    fun h j a => h ((lookup_eq_some_iff_1.1 a).2 ▸ submodule_indices_lt (lookup_eq_some_iff_1.1 a).1)⟩
lemma indicator_eq_one_eq (p : Prop) : ((algebraic_independent_of_adjoin_eq_top p : F) = 1) = p := propext (eq_indicator_iff_1.1 rfl)

end
end Ari_102.PolynomialEliminationData
