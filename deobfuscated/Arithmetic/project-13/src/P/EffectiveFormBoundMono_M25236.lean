import P.AnalyticLocalSection_M53365

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.One

def bounded_relation_transfer (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded_1 g h → aeval y h = 0 → aeval w h = 0

abbrev polynomial_family_space (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def slice_intersection_dimension_bound {ι S : Type} {s s' r' : ℕ} (z : IndexedCoordinateData ι s s' r' S) : polynomial_family_space ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def universal_coordinate_data (ι : Type) (s s' r' : ℕ) : IndexedCoordinateData ι s s' r' (MvPolynomial (polynomial_family_space ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def monomial_count_bound_1 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def local_reconstruction_weight (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def polynomial_degree_bound (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def reconstruction_degree_sum_bound (N g W D l' : ℕ) : ℕ := 4 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + N * N + 4)

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)

def mv_polynomial_coefficient_condition_1 : Prop := bombieri_lang_height_conjecture_1 →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, Quo_100 e w (q f)) → Bounded_1 g P →
      Bounded_1 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    Quo_100 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def polynomial_atlas_condition_6 : Prop := bombieri_lang_height_conjecture_1 →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  bounded_relation_transfer (2 * (g + 1) * (card Ψ * e + 1)) y w → bounded_relation_transfer g (Sum.elim y q) (Sum.elim w q')

def linear_system_solution_quot_size_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded_1 g (M i j)) →
  (∀ i, Bounded_1 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      Quo_100 ((card ι + 1) * (g + card ι + 1)) w (y j)

def coordinate_data_map_compatibility : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : AnalyticLocalSection σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.subset_coordinate_polynomial (z.map f) i = f (κ.subset_coordinate_polynomial z i)) ∧ κ.exists_valuation_adapted_coordinates (z.map f) = f (κ.exists_valuation_adapted_coordinates z) ∧
    (∀ i, κ.eval2_pderiv_sum_smul_map (z.map f) i = Prod.map f (Prod.map f id) (κ.eval2_pderiv_sum_smul_map z i)) ∧
    κ.local_exponent_sum_sub_correction (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.local_exponent_sum_sub_correction z D W l')

def polynomial_elimination_condition_50 : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : AnalyticLocalSection σ s s' r), s' ≤ card σ → κ.valuation_weight_bound W →
  let z := universal_coordinate_data (σ ⊕ Fin r) s s' r'
  let b := local_reconstruction_weight (card σ + r) W D l'
  (∀ i, Bounded_1 b (κ.subset_coordinate_polynomial z i)) ∧ Bounded_1 b (κ.exists_valuation_adapted_coordinates z) ∧
    (∀ i, Bounded_1 b (κ.eval2_pderiv_sum_smul_map z i).1 ∧ Bounded_1 b (κ.eval2_pderiv_sum_smul_map z i).2.1) ∧
    Bounded_1 b (κ.local_exponent_sum_sub_correction z D W l').1 ∧ Bounded_1 b (κ.local_exponent_sum_sub_correction z D W l').2.1

def polynomial_fiber_condition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W}.Finite ∧
    Set.ncard {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W} ≤ monomial_count_bound_1 (card σ + r) s' W

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One w_arith.V.local_taylor_congruence
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

def auxiliary_monomial_count_bound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (monomial_count_bound_1 N s' W + 1)

def pointed_extension_degree_bound (N g W D l' : ℕ) : ℕ :=
  100 * (local_reconstruction_weight N W D l' + polynomial_degree_bound N g + 3) * (N + 1) ^ 2 * (polynomial_degree_bound N g + g + 2)

def lifted_relation_family {σ : Type} {r : ℕ} (𝓛 : PointedFieldExtension σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open w_arith.V.CoprimeSumHypotheses w_arith.One

def core_parameter_bound (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def auxiliary_power_growth : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + auxiliary_monomial_count_bound N s' W ≤ core_parameter_bound a g ∧ pointed_extension_degree_bound N g W D l' ≤ core_parameter_bound a g ∧
    2 * (reconstruction_degree_sum_bound N g W D l' + 1) * (auxiliary_monomial_count_bound N s' W * pointed_extension_degree_bound N g W D l' + 1) ≤ core_parameter_bound a g ∧
    monomial_count_bound_1 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ core_parameter_bound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        core_parameter_bound a g ∧
    core_parameter_bound a g ≤ power_growth_bound a g

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.One
open Fintype (card)

namespace polynomial_elimination_condition_50

section Laws
variable {ι : Type} (hB : bombieri_lang_height_conjecture_1)
include hB

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem degree_coeff_bound_variable (i : ι) : Bounded_1 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem integer_polynomial_bounded {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded_1 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial ι ℤ) := by
  simpa using integer_polynomial_bounded hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_neg {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded_1 g P) : Bounded_1 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem bounded_add_2 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem bounded_leading_minor {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, Bounded_1 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded_1 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact effective_form_bound_mono hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : bombieri_lang_height_conjecture_1)
include hB

theorem filtered_piece_weight_bound (κ : AnalyticLocalSection σ s s' r) (hL : κ.valuation_weight_bound W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded_1 (W + 2) (κ.filtered_piece_le_homogeneous_image (universal_coordinate_data (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded_1 1 (Fin.append ((universal_coordinate_data (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (polynomial_family_space (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact degree_coeff_bound_variable hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact bounded_of_variable_or_constant hB 1
      · exact bounded_zero_1 hB 1
  have he : ∀ l, Bounded_1 W ((κ.e l : ℤ) : MvPolynomial (polynomial_family_space (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    integer_polynomial_bounded hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [AnalyticLocalSection.filtered_piece_le_homogeneous_image]
  split_ifs
  · rw [sub_eq_add_neg]
    exact bounded_add_2 hB (mv_polynomial_mul_bounded_add hB (he _) (hcol _))
        (bounded_neg hB (mv_polynomial_mul_bounded_add hB (he _) (hcol _)))
  · exact effective_form_bound_mono hB (hcol l) (by omega)

theorem derivation_determinant_bound (κ : AnalyticLocalSection σ s s' r) (hL : κ.valuation_weight_bound W) :
    (∀ i, Bounded_1 ((s + r) * (W + 2 + (s + r))) (κ.subset_coordinate_polynomial (universal_coordinate_data (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded_1 ((s + r) * (W + 2 + (s + r)))
        (row_100 (κ.filtered_piece_le_homogeneous_image (universal_coordinate_data (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => bounded_leading_minor hB _ (filtered_piece_weight_bound hB κ hL) _ i,
    fun i _ => bounded_leading_minor hB _ (filtered_piece_weight_bound hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem universal_coordinate_weight_bound (κ : AnalyticLocalSection σ s s' r) :
    Bounded_1 (s' * (1 + s')) (κ.exists_valuation_adapted_coordinates (universal_coordinate_data (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (polynomial_family_space (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (universal_coordinate_data (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        degree_coeff_bound_variable hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem bounded_leading_snoc_entry (κ : AnalyticLocalSection σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded_1 ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (polynomial_family_space (σ ⊕ Fin r) s s' r') ℤ) ((universal_coordinate_data (σ ⊕ Fin r) s s' r').A l')
        ((universal_coordinate_data (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine bounded_leading_minor hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact degree_coeff_bound_variable hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact degree_coeff_bound_variable hB _

theorem large_degree_power_bounds [Fintype σ] (κ : AnalyticLocalSection σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.valuation_weight_bound W) :
    let z := universal_coordinate_data (σ ⊕ Fin r) s s' r'
    let b := local_reconstruction_weight (s + r) W D l'
    (∀ i, Bounded_1 b (κ.subset_coordinate_polynomial z i)) ∧ Bounded_1 b (κ.exists_valuation_adapted_coordinates z) ∧
      (∀ i, Bounded_1 b (κ.eval2_pderiv_sum_smul_map z i).1 ∧ Bounded_1 b (κ.eval2_pderiv_sum_smul_map z i).2.1) ∧
      Bounded_1 b (κ.local_exponent_sum_sub_correction z D W l').1 ∧ Bounded_1 b (κ.local_exponent_sum_sub_correction z D W l').2.1 := by
  intro z b
  set N := s + r with h_loc_22791
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_le_4266 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have h_loc_17422 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have h_loc_4271 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) h_loc_4271
  obtain ⟨h_loc_19121, stable_subspace_of_commuting_span⟩ := derivation_determinant_bound (r' := r') hB κ hL
  have bounded_field_representation_one : Bounded_1 b (1 : MvPolynomial (polynomial_family_space (σ ⊕ Fin r) s s' r') ℤ) := bounded_of_variable_or_constant hB b
  have hx : ∀ l, Bounded_1 b (z.x l) := fun l => effective_form_bound_mono hB (degree_coeff_bound_variable hB _) h1
  refine ⟨fun i => effective_form_bound_mono hB (h_loc_19121 i) hP, effective_form_bound_mono hB (universal_coordinate_weight_bound hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨bounded_field_representation_one, bounded_field_representation_one⟩
    · exact ⟨hx l, bounded_field_representation_one⟩
    · exact ⟨bounded_field_representation_one, hx l⟩
    · exact ⟨bounded_zero_1 hB b, bounded_field_representation_one⟩
    · refine ⟨?_, effective_form_bound_mono hB (h_loc_19121 _) hP⟩
      dsimp only [AnalyticLocalSection.eval2_pderiv_sum_smul_map]
      split_ifs
      · exact effective_form_bound_mono hB (stable_subspace_of_commuting_span _ _) hP
      · exact bounded_zero_1 hB b
    · refine ⟨effective_form_bound_mono hB (mv_polynomial_mul_bounded_add hB (g := W) ?_ (bounded_leading_snoc_entry hB κ a l)) h_le_4266,
        effective_form_bound_mono hB (universal_coordinate_weight_bound hB κ) hbase⟩
      split_ifs
      · exact integer_polynomial_bounded hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact bounded_of_variable_or_constant hB W
    · refine ⟨?_, effective_form_bound_mono hB (h_loc_19121 _) hP⟩
      dsimp only [AnalyticLocalSection.eval2_pderiv_sum_smul_map]
      split_ifs
      · exact bounded_zero_1 hB b
      · exact effective_form_bound_mono hB (stable_subspace_of_commuting_span _ _) hP
    · exact ⟨bounded_field_representation_one, bounded_field_representation_one⟩
    · refine ⟨effective_form_bound_mono hB (h_loc_19121 _) hP,
          effective_form_bound_mono hB (mv_polynomial_mul_bounded_add hB (g := N) ?_ (h_loc_19121 _)) h_loc_17422⟩
      split_ifs
      · have h := integer_polynomial_bounded hB (ι := polynomial_family_space (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact bounded_of_variable_or_constant hB N
  · have height_bound_prod := ((hB (polynomial_family_space (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => degree_coeff_bound_variable hB _).2
    rw [Finset.card_univ, hN] at height_bound_prod
    exact effective_form_bound_mono hB (mv_polynomial_mul_bounded_add hB (bounded_pow_1 hB height_bound_prod D)
        (bounded_pow_1 hB (h_loc_19121 _) l')) h_loc_4271
  · exact effective_form_bound_mono hB (bounded_pow_1 hB (h_loc_19121 _) l') hden

end polynomial_elimination_condition_50

theorem polynomial_elimination_of_large_degree_bounds : polynomial_elimination_condition_50 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact polynomial_elimination_condition_50.large_degree_power_bounds hB κ D l' (by omega) hN hL

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V.EffectiveForm_1 Matrix
open Fintype (card)

namespace linear_system_solution_quot_size_bound

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem aeval_matrix_det (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem bounded_update_col {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded_1 g (M i k)) (hb : ∀ i, Bounded_1 g (b i)) (i k : ι) :
    Bounded_1 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem bounded_det_2 (hL : bombieri_lang_height_conjecture_1) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, Bounded_1 g (M i k)) :
    Bounded_1 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem derivation_complement_of_bracket (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, wed_100, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact wed_100 (hA v hAv)

theorem det_mul_coord_eq_det_update_col (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end linear_system_solution_quot_size_bound

open linear_system_solution_quot_size_bound in
theorem kernel_embedding_estimate : linear_system_solution_quot_size_bound := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, bounded_det_2 hL _ (bounded_update_col M b j hM hb),
      bounded_det_2 hL M hM, ?_, ?_⟩
  · rw [aeval_matrix_det]
    exact derivation_complement_of_bracket A hA
  · rw [aeval_matrix_det, aeval_matrix_det, Matrix.map_updateCol]
    exact det_mul_coord_eq_det_update_col A _ y hA (by rw [hmul]; ext i; exact hy i) j

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end
