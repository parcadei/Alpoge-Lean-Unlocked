module
public import P.ArithmeticDegreeCondition_M12419
import P.PlaceAeval_M33381

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1.NumberFieldSubfield

private abbrev genus_parameter_space (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev matrix_variable_space (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def index_tag_1 {M φ U : Type} : matrix_variable_space M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def relation_variable_substitution (g : ℕ) {M φ S U : Type} (matrix_relation_of_mem normalized_inverse_data_of_eval : U → MvPolynomial (M × φ) ℤ) :
    matrix_variable_space M φ U → MvPolynomial (genus_parameter_space g φ S ⊕ M ⊕ matrix_variable_space M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ norm_bound_operator_action : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl norm_bound_operator_action)) * X (.inr (.inl i)) ^ (norm_bound_operator_action.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (norm_bound_operator_action.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ norm_bound_operator_action : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, norm_bound_operator_action.1, norm_bound_operator_action.2)))) *
        X (.inr (.inl i)) ^ (norm_bound_operator_action.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (norm_bound_operator_action.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (normalized_inverse_data_of_eval u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (matrix_relation_of_mem u)

open MvPolynomial in
private theorem partial_rename_outside_range {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem pderiv_aux_of_rank_le (g : ℕ) {M φ S U : Type}
    (matrix_relation_of_mem normalized_inverse_data_of_eval : U → MvPolynomial (M × φ) ℤ) (r j : matrix_variable_space M φ U) (h_loc_17545 : j ≠ r)
    (hrk : index_tag_1 r ≤ index_tag_1 j) :
    pderiv (.inr (.inr j)) (relation_variable_substitution (S := S) g matrix_relation_of_mem normalized_inverse_data_of_eval r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [relation_variable_substitution, index_tag_1, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      partial_rename_outside_range]

open MvPolynomial in
private theorem pderiv_aux_none (g : ℕ) {M φ S U : Type}
    (matrix_relation_of_mem normalized_inverse_data_of_eval : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (relation_variable_substitution (S := S) g matrix_relation_of_mem normalized_inverse_data_of_eval none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (relation_variable_substitution (S := S) g matrix_relation_of_mem normalized_inverse_data_of_eval (some (.inl i))) =
      ∑ norm_bound_operator_action : Fin (g + 1) × Fin (g + 1), X (.inl (.inl norm_bound_operator_action)) * X (.inr (.inl i)) ^ (norm_bound_operator_action.2 : ℕ) *
        (((norm_bound_operator_action.1 : ℕ) : MvPolynomial (genus_parameter_space g φ S ⊕ M ⊕ matrix_variable_space M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((norm_bound_operator_action.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (relation_variable_substitution (S := S) g matrix_relation_of_mem normalized_inverse_data_of_eval (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (relation_variable_substitution (S := S) g matrix_relation_of_mem normalized_inverse_data_of_eval (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (normalized_inverse_data_of_eval u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [relation_variable_substitution]
  · intro i
    simp [relation_variable_substitution, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [relation_variable_substitution, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            genus_parameter_space g φ S ⊕ M ⊕ matrix_variable_space M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            genus_parameter_space g φ S ⊕ M ⊕ matrix_variable_space M φ U)) w) = 0 :=
      fun w => partial_rename_outside_range _ _ (fun p => by simp) w
    simp [relation_variable_substitution, Derivation.leibniz, h0]

private theorem auxiliary_polynomial_bounded_1 (h_le_2249 : bombieri_lang_height_conjecture_1) (g : ℕ) {M φ S U : Type}
    (matrix_relation_of_mem normalized_inverse_data_of_eval : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, Bounded_1 g (matrix_relation_of_mem u)) (hb : ∀ u, Bounded_1 g (normalized_inverse_data_of_eval u))
    (r : matrix_variable_space M φ U) : Bounded_1 (3 * (g + 2) ^ 2) (relation_variable_substitution (S := S) g matrix_relation_of_mem normalized_inverse_data_of_eval r) := by
  classical
  set V := genus_parameter_space g φ S ⊕ M ⊕ matrix_variable_space M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → Bounded_1 a P → Bounded_1 b P :=
    fun {a b P} h hP => (h_le_2249 V V a b P P).1 h hP
  have hX : ∀ v : V, Bounded_1 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (h_le_2249 V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, Bounded_1 a P → Bounded_1 a (-P) :=
    fun {a P} hP => (h_le_2249 V V a 0 P P).2.2.2.2.1 hP
  have log_height_add_le_of_finrank_le : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded_1 a P → Bounded_1 a Q →
      Bounded_1 (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (h_le_2249 V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, Bounded_1 a P → Bounded_1 b Q →
      Bounded_1 (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (h_le_2249 V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have ten_101 : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), Bounded_1 a P → Bounded_1 (k * a) (P ^ k) :=
    fun {a P} k hP => (h_le_2249 V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have h_loc_25116 : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), Bounded_1 a P →
      Bounded_1 a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (h_le_2249 (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, Bounded_1 a (f i)) → Bounded_1 (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((h_le_2249 V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, Bounded_1 a P → Bounded_1 a Q →
      Bounded_1 (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact log_height_add_le_of_finrank_le hP (hneg hQ)
  have h_loc_5629 : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      Bounded_1 (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (ten_101 b (hX t))) (ten_101 a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      Bounded_1 (2 * g + 1 + (g + 1) ^ 2) (∑ norm_bound_operator_action : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c norm_bound_operator_action) *
        MvPolynomial.X t ^ (norm_bound_operator_action.2 : ℕ) * MvPolynomial.X y ^ (norm_bound_operator_action.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun norm_bound_operator_action _ => h_loc_5629 (c norm_bound_operator_action) t y norm_bound_operator_action.1 norm_bound_operator_action.2 (Nat.lt_succ_iff.mp norm_bound_operator_action.1.2)
        (Nat.lt_succ_iff.mp norm_bound_operator_action.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      Bounded_1 (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (ten_101 b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (h_loc_25116 _ (hb u)) (hX _)
    · exact mono (by omega) (h_loc_25116 _ (ha u))

private def extended_component_weight {L M φ U : Type} [Zero L] (matrix_lattice_of_coprime_level binary_component : M → L) (h_arg_867 : M × φ → L) (nilpotent_ad_exp : U → L) :
    M ⊕ matrix_variable_space M φ U → L
  | .inl i => matrix_lattice_of_coprime_level i
  | .inr none => 0
  | .inr (some (.inl i)) => binary_component i
  | .inr (some (.inr (.inl p))) => h_arg_867 p
  | .inr (some (.inr (.inr u))) => nilpotent_ad_exp u

private def coordinate_sum_function {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (isa_101 : φ × Fin (g + 1) × Fin (g + 1) → F) (coordinate_transform : φ × Fin (g + 1) → F) (cS : S → F) :
    genus_parameter_space g φ S → F
  | .inl norm_bound_operator_action => c₀ norm_bound_operator_action
  | .inr (.inl p) => isa_101 p
  | .inr (.inr (.inl p)) => coordinate_transform p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem number_field_polynomial_estimate_27 : iterated_mv_polynomial_growth := by
  intro hV h_loc_12207 h_le_2249 hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S orbit_height h_loc_9617 exists_weighted_homogeneous_monic_relation h_loc_19600
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨h_loc_9509, h_loc_8440⟩ := hR F K P₀ t y D g H orbit_height h_loc_9617 exists_weighted_homogeneous_monic_relation h_loc_19600
  have hH : 0 ≤ H := (binary_height_nonneg P₀).trans h_loc_19600
  obtain ⟨h_loc_1514, h_loc_5913, h_le_889, h_loc_11711⟩ := window_iterate_bounds h_loc_12207 hG g
  obtain ⟨hN1, hN2, size_le_theta_pow, polynomial_relations, polynomial_valuation_data, h_le_5182, polynomial_data_11⟩ := construction_size_bound g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard h_loc_1514 h_loc_5913 h_le_889 h_loc_11711
  have height_cons_one_le_sum : ∀ O : poi_100 F K, value_1 O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have h_loc_13598 := hrep
  choose Af ProductCoordinateModel h_exists_12 h_mem_1346 h_loc_8252 h_le_7142 h_arg_5631 h_arg_4736 using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, Bounded_1 g a ∧ Bounded_1 g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose matrix_relation_of_mem normalized_inverse_data_of_eval h_lt_297 h_le_1937 hne_101 hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (matrix_relation_of_mem u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (hne_101 u))
  set local_section_family : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with h_loc_19448
  have h_ne_zero_911 : local_section_family ≠ 0 := derivative_eval_ne_zero orbit_height
  obtain ⟨h_le_6221, h_arg_5389⟩ := coeff_coeff_derivative P₀ g exists_weighted_homogeneous_monic_relation
  have h_loc_12371 : SubmoduleLimitModel F t y g (H + g + 1) local_section_family := by
    refine ⟨derivative P₀, 1, one_ne_zero, h_le_6221, by simp, fun i j => ?_, fun j => ?_,
      by simp [h_loc_19448]⟩
    · rw [h_arg_5389]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (height_nat_mul_le _ _).trans ?_
        have := coeff_height_le_binary_height P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := exists_weighted_homogeneous_monic_relation.1; omega),
          Polynomial.coeff_zero, zero_mul, (height_zero_and_one_1).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(height_zero_and_one_1).1, (height_zero_and_one_1).2] <;> positivity
  obtain ⟨-, h_loc_15577⟩ := hR F K P₀ t y D g (H + g + 1) orbit_height h_loc_9617 exists_weighted_homogeneous_monic_relation (by linarith)
  have h_ne_zero_825 : ∀ f, aeval t (ProductCoordinateModel f) ≠ 0 := fun f h => orbit_height.transcendental ⟨ProductCoordinateModel f, h_exists_12 f, h⟩
  have h_loc_17333 : ∀ f, SubmoduleLimitModel F t y g H (aeval t (ProductCoordinateModel f)) := by
    intro f
    refine ⟨Polynomial.C (ProductCoordinateModel f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_loc_8252 f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_arg_5631 f j
      · simp [(height_zero_and_one_1).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(height_zero_and_one_1).1, (height_zero_and_one_1).2, hH]
  let h_loc_3136 : K → Set (poi_100 F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (value_1 O t) + ht (value_1 O y)) < ht (value_1 O a)}
  let B : Set (poi_100 F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | value_1 O local_section_family = 0} ∪ ⋃ f, ({O | value_1 O (aeval t (ProductCoordinateModel f)) = 0} ∪ h_loc_3136 (Φ f))
  have h_loc_16384 : ∀ f, (h_loc_3136 (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : h_loc_3136 (Φ f) = ∅ := by
        ext O
        simp only [h_loc_3136, hf, height_cons_one_le_sum, (height_zero_and_one_1).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := abc_height_nonneg (value_1 O t); have := abc_height_nonneg (value_1 O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((h_loc_8440 _ _ (h_loc_13598 f) (h_loc_13598 f)).2.1 hf)
  have h_le_2768 : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : poi_100 F K | value_1 O local_section_family = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_loc_15577 _ _ h_loc_12371 h_loc_12371).2.1 h_ne_zero_911)
    have h2 : ∀ f, ({O : poi_100 F K | value_1 O (aeval t (ProductCoordinateModel f)) = 0} ∪ h_loc_3136 (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((h_loc_8440 _ _ (h_loc_17333 f) (h_loc_17333 f)).2.1 (h_ne_zero_825 f))) (h_loc_16384 f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add h_loc_9509 h1)) (encard_union_le_iterate _ _ h2)).trans ?_)
    exact_mod_cast size_le_theta_pow
  have h_loc_15656 : ∀ O : poi_100 F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], DegreeLe_1 Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← sum_bivariate_coeff_eq_eval Q g hQ t y]
    exact sum_mem fun norm_bound_operator_action _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have h_loc_20794 : ∀ O : poi_100 F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← fin_sum_eq_aeval Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have hlo_168 : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ value_1 O local_section_family ≠ 0 ∧
      (∀ f, value_1 O (aeval t (ProductCoordinateModel f)) ≠ 0) ∧
      (∀ f, ht (value_1 O (Φ f)) ≤ G g * (1 + H + ht (value_1 O t) + ht (value_1 O y))) := by
    intro O hO
    simp only [B, h_loc_3136, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have h_loc_9189 : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, h_loc_12674, -⟩ := hlo_168 O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (ProductCoordinateModel f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← h_arg_4736 f, inv_mul_cancel_left₀ (h_ne_zero_825 f)]
    rw [this]
    exact mul_mem (hinv _ (h_loc_12674 f)) (h_loc_15656 O ht hy _ (h_mem_1346 f))
  let c : genus_parameter_space g φ {c // c ∈ S} → F := coordinate_sum_function g (fun norm_bound_operator_action => (P₀.coeff norm_bound_operator_action.1).coeff norm_bound_operator_action.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (ProductCoordinateModel p.1).coeff p.2) fun s => s.1
  let co : P.L → matrix_variable_space M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (matrix_relation_of_mem u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (normalized_inverse_data_of_eval u))
  have h_loc_8605 : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_loc_2989 : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨genus_parameter_space g φ {c // c ∈ S}, matrix_variable_space M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, relation_variable_substitution (S := {c // c ∈ S}) g matrix_relation_of_mem normalized_inverse_data_of_eval, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, h_le_2768, ?_, ?_⟩
  · calc Fintype.card (genus_parameter_space g φ {c // c ∈ S} ⊕ M ⊕ matrix_variable_space M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [genus_parameter_space, matrix_variable_space, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (h_le_2249 _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (auxiliary_polynomial_bounded_1 h_le_2249 g matrix_relation_of_mem normalized_inverse_data_of_eval h_lt_297 h_le_1937 r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (norm_bound_operator_action | p | p | s)
      · exact (coeff_height_le_binary_height P₀ _ _).trans h_loc_19600
      · exact h_le_7142 _ _ _
      · exact h_arg_5631 _ _
      · exact (hS s.1 s.2).2
    have int_109 : Fintype.card (genus_parameter_space g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (genus_parameter_space g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [genus_parameter_space, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := polynomial_data_11
    calc ∑ j, ht (c j) ≤ ∑ _j : genus_parameter_space g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (genus_parameter_space g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast int_109) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      polynomial_relations)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((mv_polynomial_total_degree_map_le _ _).trans (h_lt_297 u).1).trans polynomial_valuation_data,
        by rw [h_loc_8605]; exact hane u⟩
    · exact ⟨((mv_polynomial_total_degree_map_le _ _).trans (h_le_1937 u).1).trans polynomial_valuation_data,
        by rw [h_loc_8605]; exact hne_101 u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := hlo_168 O hO
    exact ⟨ht, hy, h_loc_9189 O hO, hD⟩
  · intro x z hx hz h_arg_3257
    have hxg := fun i => hlo_168 (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = value_1 (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have h_loc_11534 : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (h_loc_9189 _ (hx p.1) p.2)).1
    have h_loc_2963 : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => value_1 (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (h_loc_9189 _ (hx p.1) p.2)).2
    have h_loc_504 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (matrix_relation_of_mem u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (matrix_relation_of_mem u)) =
          aeval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (matrix_relation_of_mem u) := by
      intro u; rw [← h_loc_2963]; exact place_aeval z _ h_loc_11534 (matrix_relation_of_mem u)
    have h_ne_zero_1238 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (normalized_inverse_data_of_eval u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (normalized_inverse_data_of_eval u)) =
          aeval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (normalized_inverse_data_of_eval u) := by
      intro u; rw [← h_loc_2963]; exact place_aeval z _ h_loc_11534 (normalized_inverse_data_of_eval u)
    have h_analytic_53 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (matrix_relation_of_mem u) ≠ 0 := by
      intro u
      have := h_arg_3257 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_loc_2989] at this
    have h_le_6269 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (normalized_inverse_data_of_eval u) ≠ 0 := by
      intro u
      have := h_arg_3257 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_loc_2989] at this
    have h_le_5357 : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (normalized_inverse_data_of_eval u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (matrix_relation_of_mem u)) := by
      intro u
      have analytic_polynomial_condition_of_special_linear : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (normalized_inverse_data_of_eval u)) ≠ 0 := by
        rw [(h_ne_zero_1238 u).2]; exact h_le_6269 u
      have hinv := hz.inv _ (h_ne_zero_1238 u).1 analytic_polynomial_condition_of_special_linear
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (normalized_inverse_data_of_eval u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (matrix_relation_of_mem u) := by
        rw [← hab u, inv_mul_cancel_left₀ (hne_101 u)]
      have h_le_5357 : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (h_loc_504 u).1
      refine ⟨h_le_5357, ?_⟩
      rw [← point_val_mul_1 z h_le_5357 (h_ne_zero_1238 u).1, mul_comm, hab u]
    let W : M ⊕ matrix_variable_space M φ {u // u ∈ 𝒰} → P.L := extended_component_weight (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have h_le_6360 : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact h_loc_11534 p
      · exact (h_le_5357 u).1
    have hme_109 : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, extended_component_weight, P.partial_coordinate, h_loc_9617, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (relation_variable_substitution (S := {c // c ∈ S}) g matrix_relation_of_mem normalized_inverse_data_of_eval r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [relation_variable_substitution, W, extended_component_weight]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [orbit_height.root, map_zero])
        rw [← sum_bivariate_coeff_eq_eval P₀ g exists_weighted_homogeneous_monic_relation t y]
        simp [relation_variable_substitution, W, extended_component_weight, c, coordinate_sum_function, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((ProductCoordinateModel f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ norm_bound_operator_action : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff norm_bound_operator_action.1).coeff norm_bound_operator_action.2) *
              t ^ (norm_bound_operator_action.2 : ℕ) * y ^ (norm_bound_operator_action.1 : ℕ) = 0 := by
          rw [fin_sum_eq_aeval (ProductCoordinateModel f) g (h_loc_8252 f) t, sum_bivariate_coeff_eq_eval (Af f) g (h_mem_1346 f) t y, h_arg_4736 f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [relation_variable_substitution, W, extended_component_weight, c, coordinate_sum_function]
      · have := hab u
        simp [relation_variable_substitution, W, extended_component_weight, MvPolynomial.aeval_rename, Function.comp_def, this]
    have h_lt_62 : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact h_le_6360 l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have h_loc_5323 : ∀ Q : MvPolynomial
        (genus_parameter_space g φ {c // c ∈ S} ⊕ M ⊕ matrix_variable_space M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (place_aeval z _ h_lt_62 Q).2.symm
    have dif_105 : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (relation_variable_substitution (S := {c // c ∈ S}) g matrix_relation_of_mem normalized_inverse_data_of_eval i))).det ≠ 0 := by
      obtain ⟨d0, exists_gl_of_dyadic_inverse, fderiv_coordinate_map, du⟩ := pderiv_aux_none (S := {c // c ∈ S}) g matrix_relation_of_mem normalized_inverse_data_of_eval
      refine det_ne_zero_of_rank_triangular _ index_tag_1 (fun r j h_loc_17545 hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, pderiv_aux_of_rank_le g matrix_relation_of_mem normalized_inverse_data_of_eval r j h_loc_17545 hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, exists_gl_of_dyadic_inverse, h_loc_5323]
          have hK := congrArg (P.x (.inr i)) (bivariate_eval_eq_sum_1 P₀ g exists_weighted_homogeneous_monic_relation t y)
          rw [← h_loc_19448] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ norm_bound_operator_action : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl norm_bound_operator_action)) *
                MvPolynomial.X (.inr (.inl i)) ^ (norm_bound_operator_action.2 : ℕ) *
                (((norm_bound_operator_action.1 : ℕ) : MvPolynomial
                  (genus_parameter_space g φ {c // c ∈ S} ⊕ M ⊕ matrix_variable_space M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((norm_bound_operator_action.1 : ℕ) - 1))) =
                P.x (.inr i) local_section_family := by
            rw [← hK]
            simp [W, extended_component_weight, c, coordinate_sum_function, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i local_section_family (h_loc_15656 _ (hxg i).1 (hxg i).2.1 _ h_le_6221)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, fderiv_coordinate_map, h_loc_5323]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (genus_parameter_space g φ {c // c ∈ S} ⊕ M ⊕ matrix_variable_space M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (ProductCoordinateModel f)) := by
            rw [← fin_sum_eq_aeval (ProductCoordinateModel f) g (h_loc_8252 f) t]
            simp [W, extended_component_weight, c, coordinate_sum_function, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (h_loc_20794 _ (hxg i).1 _ (h_loc_8252 f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, h_loc_5323, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                genus_parameter_space g φ {c // c ∈ S} ⊕ M ⊕ matrix_variable_space M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (h_ne_zero_1238 u).2]
          exact h_le_6269 u
    have h_loc_9241 := derivation_specialization_relation z (relation_variable_substitution (S := {c // c ∈ S}) g matrix_relation_of_mem normalized_inverse_data_of_eval) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) h_le_6360 (fun s l => hz.der_100 _ _ (h_le_6360 l)) hme_109
      heq dif_105
    refine ⟨fun u hu => ⟨(h_le_5357 ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), h_loc_9241, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (h_le_5357 ⟨u, hu⟩).2
      rw [h0, zero_mul, (h_loc_504 ⟨u, hu⟩).2] at this
      exact h_analytic_53 ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = value_1 (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = value_1 (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have h_analytic_55 : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = value_1 (x p.1) (Φ p.2) :=
        fun p => congrFun h_loc_2963 p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (value_1 (x i) t) + (0 + (∑ i, ht (value_1 (x i) y) +
          (∑ p : M × φ, ht (value_1 (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, extended_component_weight, ht', hy', h_analytic_55,
          (point_val_zero_one z).1, (height_zero_and_one_1).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (frame_height_estimate g (G g) H hM hφ hU hH (fun i => ht (value_1 (x i) t))
        (fun i => ht (value_1 (x i) y)) (fun p => ht (value_1 (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => abc_height_nonneg _) (fun _ => abc_height_nonneg _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (value_1 (x p.1) t) + ht (value_1 (x p.1) y)) =
            1 + H + (ht (value_1 (x p.1) t) + ht (value_1 (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have analytic_polynomial_condition_of_special_linear := h_le_6269 u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (matrix_relation_of_mem u) *
            (aeval (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (normalized_inverse_data_of_eval u))⁻¹ := by
          rw [← (h_loc_504 u).2, ← (h_le_5357 u).2, (h_ne_zero_1238 u).2, mul_inv_cancel_right₀ analytic_polynomial_condition_of_special_linear]
        rw [hq]
        refine (height_mul_le_2 _ _).trans ?_
        rw [number_field_ht_inv]
        have h1 := hE F (M × φ) g (matrix_relation_of_mem u) (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (h_lt_297 u)
        have h2 := hE F (M × φ) g (normalized_inverse_data_of_eval u) (fun p : M × φ => value_1 (x p.1) (Φ p.2)) (h_le_1937 u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_5182) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (abc_height_nonneg (value_1 (x i) t)) (abc_height_nonneg (value_1 (x i) y))
        linarith

end Corollaries_1.Curves_1
