import P.SmoothDiscriminantChart_M72512

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

namespace PolynomialSubstitution_10

section fractional_ideal_integral_scaling
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]

def witt_bound_ideal (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (Pol_101 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})

lemma mem_witt_bound_ideal_iff {B : ℕ} {P : Pol_101 S fun _ : κ => m + 1} :
    P ∈ witt_bound_ideal p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold witt_bound_ideal
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

lemma coefficient_eq_zero_of_index_le {B : ℕ} {P : Pol_101 S fun _ : κ => m + 1}
    (hP : P ∈ witt_bound_ideal p m Γ κ S B) {I : Mat_100 fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_witt_bound_ideal_iff.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)

lemma index_add (a b : Mat_100 fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]

lemma index_pos_of_ne_zero [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : Mat_100 fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr wed_100))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using wed_100
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)

def atlas_weighted_degree_condition (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : Pol_101 S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a

lemma atlas_weighted_degree_condition.mul {a b : ℕ} {P P' : Pol_101 S fun _ : κ => m + 1}
    (hP : atlas_weighted_degree_condition p m Γ a P) (hP' : atlas_weighted_degree_condition p m Γ b P') :
        atlas_weighted_degree_condition p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [index_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma atlas_weighted_degree_condition.pow {a : ℕ} {P : Pol_101 S fun _ : κ => m + 1} (hP : atlas_weighted_degree_condition p m Γ a P)
    (n : ℕ) : atlas_weighted_degree_condition p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

lemma index_bound_of_constant_coeff_zero [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : Pol_101 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : atlas_weighted_degree_condition p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact index_pos_of_ne_zero hΓ this

lemma pow_mem_witt_bound_ideal [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : Pol_101 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ witt_bound_ideal p m Γ κ S B := by
  rw [mem_witt_bound_ideal_iff]
  intro a ha
  have := ((index_bound_of_constant_coeff_zero (p := p) hΓ hP).pow B) a ha
  simpa using this

private lemma is_unit_mod_witt_bound [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : Pol_101 S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (witt_bound_ideal p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (witt_bound_ideal p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (witt_bound_ideal p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact pow_mem_witt_bound_ideal hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end fractional_ideal_integral_scaling

section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def integer_graded_submodule (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥

lemma monotone_integer_filtration : Monotone (integer_graded_submodule K S) := by
  intro a b hab
  unfold integer_graded_submodule
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl

lemma one_mem_integer_filtration_zero : (1 : S) ∈ integer_graded_submodule K S 0 := by
  simp [integer_graded_submodule]

lemma integer_filtration_mul_le (a b : ℤ) : integer_graded_submodule K S a * integer_graded_submodule K S b ≤ integer_graded_submodule K S (a + b) := by
  unfold integer_graded_submodule
  split_ifs with ha hb hab hab <;> simp_all
  omega

def power_mul_truncated_linear_weight (p m Γ : ℕ) {κ : Type} (v : RelationTerm fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

lemma relation_weight_eq_index (I : Mat_100 fun _ : κ => m + 1) :
    Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, power_mul_truncated_linear_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

lemma eq_zero_of_negative_filtration {z : ℤ} {s : S} (h : s ∈ integer_graded_submodule K S z) (hz : z < 0) :
    s = 0 := by
  unfold integer_graded_submodule at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing

section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def witt_growth_condition (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    integer_graded_submodule K S (Finsupp.weight (power_mul_truncated_linear_weight p m Γ) I - p ^ j * (γ - 2 * j))

lemma witt_constant_growth (a : WittVector p S) :
    witt_growth_condition p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold integer_graded_submodule
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma support_polynomial_top_coeff (v : RelationTerm fun _ : κ => m + 1) :
    (exists_universal_support_polynomial p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos v.2]
  rfl

lemma witt_coordinate_growth (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    witt_growth_condition p m Γ K (κ := κ) Γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, wed_100⟩ : ∃ v : RelationTerm fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [wed_100]
  have h_ne_41 : j = v.1.2 := by rw [wed_100]
  rw [ho, h_ne_41, support_polynomial_top_coeff v, coeff_X']
  split_ifs with h
  · subst h
    unfold integer_graded_submodule
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, power_mul_truncated_linear_weight]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _

lemma witt_growth_condition.local_approximation_of_place_bounds {γ : ℤ} {a : WittVector p (Pol_101 S fun _ : κ => m + 1)}
    (h : witt_growth_condition p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : Mat_100 fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine eq_zero_of_negative_filtration (h j hj I) ?_
  rw [relation_weight_eq_index]
  omega

include K in
lemma witt_support_power_coeff_bound (hSub : CharacteristicPhaseAction) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) b * exists_universal_support_polynomial p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ witt_bound_ideal p m Γ κ S B := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul, -⟩ := hSub p m K S κ (integer_graded_submodule K S) (power_mul_truncated_linear_weight p m Γ) monotone_integer_filtration
    one_mem_integer_filtration_zero integer_filtration_mul_le
  have hh : witt_growth_condition p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) b * exists_universal_support_polynomial p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (witt_constant_growth (K := K) (Γ := Γ) b) (witt_coordinate_growth (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (log_height_add_le_of_finrank_le _ _ _ this this).2
  have ten_101 : ∀ r : ℕ, witt_growth_condition p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) b * exists_universal_support_polynomial p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := witt_constant_growth (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [mem_witt_bound_ideal_iff]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((ten_101 n).local_approximation_of_place_bounds hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have form_nonneg_of_mem : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error

section AnalyticLocalSection
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]

private lemma dvd_cleared_substitution {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    MonicPlaneModel n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

lemma truncate_eq_zero_of_coeff_eq_zero {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp

lemma orbit_separation_identity {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring

lemma unit_power_coordinate_identity (x u' : WittCoordinateLift p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* Pol_101 S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * C' u₁ *
      exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none
    deform_witt_coordinates p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * exists_universal_support_polynomial p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * exists_universal_support_polynomial p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * exists_universal_support_polynomial p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * exists_universal_support_polynomial p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact orbit_separation_identity _ _ _ _ _ _ _ _ _ hx hg
end AnalyticLocalSection

section dedekind_domain_field_condition_2
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

def witt_specialization (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (Pol_101 S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff

lemma witt_map_constant_projection {κ : Type} (a : WittVector p S) :
    witt_specialization p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [witt_specialization, WittVector.constantCoeff_apply, WittVector.map_coeff]

lemma universal_coordinate_maps_to_zero {κ : Type} (o : κ) :
    witt_specialization p m S κ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, wed_100⟩ : ∃ v : RelationTerm fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [wed_100]
  have h0 : (0 : ℕ) = v.1.2 := by rw [wed_100]
  simp only [witt_specialization, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, support_polynomial_top_coeff v, constantCoeff_X]

lemma sum_zero_pow_eq_one {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

lemma deformed_witt_constant_coeff (x : WittCoordinateLift p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    witt_specialization p m S (Option ι) (deform_witt_coordinates p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [deform_witt_coordinates, witt_power_term, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, witt_map_constant_projection, universal_coordinate_maps_to_zero, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, sum_zero_pow_eq_one hn]
end dedekind_domain_field_condition_2

section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]

def witt_auxiliary_term (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (Pol_101 S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) *
    exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none

def extend_witt_coordinates (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : WittCoordinateLift p ι S) :
    WittCoordinateLift p ι (Pol_101 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l))

def lifted_witt_coordinates (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : WittCoordinateLift p ι S) :
    ι → Pol_101 S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i

omit [CharP K p] [Fintype ι] in
lemma map_witt_eval {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : WittCoordinateLift p ι T) (Q : Pol_101 K dep) :
    f (ev K dep x Q) = ev K dep (WittCoordinateLift.map f.toRingHom x) Q := by
  unfold ev WittCoordinateLift.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

lemma witt_lift_universal_relation (hSub : CharacteristicPhaseAction) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : AnalyticCoordinateData K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : WittCoordinateLift p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, MonicPlaneModel (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : WittCoordinateLift p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (witt_bound_ideal p m Γ (Option ι) S B)
        ((witt_auxiliary_term p m ι u δ).coeff 0 ^ (N * p ^ m) * witt_lift_polynomial p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (witt_bound_ideal p m Γ (Option ι) S B)
        ((∏ l, (deform_witt_coordinates p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (witt_auxiliary_term p m ι u δ) (extend_witt_coordinates p m u'))
            fun l => WittVector.teichmuller p (lifted_witt_coordinates p m n t l)) R) := by
  set J := witt_bound_ideal p m Γ (Option ι) S B with blo_104
  set mk := Ideal.Quotient.mk J with uniform_intermediate_valuation_condition_1
  have form_nonneg_of_mem : 0 < n := by omega
  have house_zero_2 : ∀ w : WittVector p (Pol_101 S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = witt_specialization p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((WittCoordinateLift.map mk (deform_witt_coordinates p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [WittCoordinateLift.map, WittVector.map_coeff]
    exact is_unit_mod_witt_bound hΓ (by
        rw [house_zero_2, deformed_witt_constant_coeff _ _ _ _ _ form_nonneg_of_mem]; exact hx l)
  have h_loc_12483 : IsUnit ((WittVector.map mk (witt_auxiliary_term p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine is_unit_mod_witt_bound hΓ ?_
    rw [house_zero_2]
    simp only [witt_auxiliary_term, map_add, map_mul, map_natCast, witt_map_constant_projection, universal_coordinate_maps_to_zero, mul_zero,
        add_zero]
    exact hu0
  have h_loc_24190 : ∀ l, ((-(exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, house_zero_2, universal_coordinate_maps_to_zero, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (pow_mem_witt_bound_ideal hΓ hc B)
  have htU : ∀ l, mk (lifted_witt_coordinates p m n t l) * (WittCoordinateLift.map mk (extend_witt_coordinates p m u') l).coeff 0 =
      (WittVector.map mk (witt_auxiliary_term p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [WittCoordinateLift.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : lifted_witt_coordinates p m n t l * (extend_witt_coordinates p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [lifted_witt_coordinates, extend_witt_coordinates, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (h_loc_24190 l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [witt_auxiliary_term, h, WittVector.map_coeff]
  have h_loc_7339 : ∀ l, MonicPlaneModel (m + 1) (WittCoordinateLift.map mk (deform_witt_coordinates p m x u₁ e δ n) l *
      WittVector.map mk (witt_auxiliary_term p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (witt_auxiliary_term p m ι u δ) ^ (e l).toNat * WittCoordinateLift.map mk (extend_witt_coordinates p m u') l) :=
      fun l => by
    have hrel := unit_power_coordinate_identity (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * exists_universal_support_polynomial p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have h_loc_22248 : deform_witt_coordinates p m x u₁ e δ n l * witt_auxiliary_term p m ι u δ ^ (-e l).toNat =
        witt_auxiliary_term p m ι u δ ^ (e l).toNat * extend_witt_coordinates p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply truncate_eq_zero_of_coeff_eq_zero
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact witt_support_power_coeff_bound (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [dvd_cleared_substitution]
    simp only [WittCoordinateLift.map]
    rw [← map_pow, ← map_mul, h_loc_22248, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((Pol_101 S fun _ : Option ι => m + 1) ⧸ J) (WittCoordinateLift.map mk (deform_witt_coordinates p m x u₁ e δ n))
    (WittCoordinateLift.map mk (extend_witt_coordinates p m u')) (WittVector.map mk (witt_auxiliary_term p m ι u δ))
    (fun l => mk (lifted_witt_coordinates p m n t l)) hxU h_loc_12483 htU h_loc_7339
  have h_loc_14729 : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (WittCoordinateLift.map mk (deform_witt_coordinates p m x u₁ e δ n)) Q =
      mk (witt_lift_polynomial p m Q x u₁ e δ n) := by
    rw [witt_lift_polynomial, ← h_loc_14729, ← map_witt_eval]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (witt_auxiliary_term p m ι u δ))
      (WittCoordinateLift.map mk (extend_witt_coordinates p m u'))) fun l => WittVector.teichmuller p (mk (lifted_witt_coordinates p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (witt_auxiliary_term p m ι u δ) (extend_witt_coordinates p m u'))
        fun l => WittVector.teichmuller p (lifted_witt_coordinates p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (map_witt_eval (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [h_loc_14729]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, WittCoordinateLift.map, WittVector.map_coeff] using key
end Identity

end PolynomialSubstitution_10

end w_arith.FixedDegree_1
