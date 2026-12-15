module
public import P.PolynomialSizeBounds_M02302

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1
    w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.local_taylor_congruence
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem one_mem_weight_filtration {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  rw [mem_iff_support_weight_le]
  intro a ha
  rw [show (1 : Pol_101 K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, finrank_adjoin_le_card_of_galois_labels, map_zero]

private theorem mem_weight_filtration_mono_2 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans h

private theorem variable_mem_weight_filtration_const_two {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : RelationTerm dep) :
    (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 (exists_monic_division_degree_bound p v) := by
  classical
  rw [mem_iff_support_weight_le]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem prod_pow_mem_weight_filtration_1 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → Pol_101 K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ weight_filtration_1 p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ weight_filtration_1 p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem atlas_filtration_bound {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ}
    {K : Type} [CommRing K] (φ : RelationTerm dep → Pol_101 K h_loc_2562) (hφ : ∀ w, φ w ∈ weight_filtration_1 p h_loc_2562 K 1 (exists_monic_division_degree_bound p w))
    {γ : ℝ} {R : Pol_101 K dep} (hR : R ∈ weight_filtration_1 p dep K 1 γ) : bind₁ φ R ∈ weight_filtration_1 p h_loc_2562 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_mono_2 (prod_pow_mem_weight_filtration_1 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (mem_iff_support_weight_le.1 hR a ha)
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem ev_const {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : WittCoordinateLift p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem prime_power_ratio_cancel_1 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem support_exponent_sum_bound {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def exists_geometric_bound_of_generators {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : RelationTerm fun _ : ι => n := ⟨(i, j), h⟩

section scalar_tower_polynomial_relation_condition
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem initial_weight_membership {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (exists_geometric_bound_of_generators i 0 hn) : Pol_101 K fun _ : ι => n) ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : exists_monic_division_degree_bound p (exists_geometric_bound_of_generators i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [exists_monic_division_degree_bound, exists_geometric_bound_of_generators]
  rw [← e]
  exact variable_mem_weight_filtration_const_two _

omit [Fact p.Prime] in
private theorem witt_eval_variable_zero {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (exists_geometric_bound_of_generators i 0 hn)) = (z i).coeff 0 := by
  rw [ev_variable]
  rfl

private def constant_degree_atlas {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    Pol_101 K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (exists_geometric_bound_of_generators l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem eval_nested_witt_polynomial {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : WittCoordinateLift p κ S) :
    ev K _ z (constant_degree_atlas hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [constant_degree_atlas, map_sum, map_mul, map_prod, map_pow, ev_const, witt_eval_variable_zero]

private theorem constant_degree_pow_mem {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    constant_degree_atlas hn G ^ p ^ (n - 1) ∈ weight_filtration_1 p (fun _ : κ => n) K 1 d := by
  have h1 : constant_degree_atlas hn G ∈
      weight_filtration_1 p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (mem_weight_filtration_mono_2 (prod_pow_mem_weight_filtration_1 Finset.univ
      (fun l => X (exists_geometric_bound_of_generators l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => initial_weight_membership hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_exponent_sum_bound hG hα) (by positivity)
  refine mem_weight_filtration_mono_2 (pow_mem_weight_filtration_4 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, prime_power_ratio_cancel_1 hn, one_mul]

private def homogenized_polynomial_substitution {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    Pol_101 K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (exists_geometric_bound_of_generators (.inr (some l)) 0 hn) ^ α l) *
    X (exists_geometric_bound_of_generators (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem eval_polynomial_substitution_1 {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : WittCoordinateLift p (ζ ⊕ Option Φ) S) :
    ev K _ z (homogenized_polynomial_substitution (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [homogenized_polynomial_substitution, map_sum, map_mul, map_prod, map_pow, ev_const, witt_eval_variable_zero]

private theorem polynomial_substitution_mem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    homogenized_polynomial_substitution (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ weight_filtration_1 p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : homogenized_polynomial_substitution (ζ := ζ) hn d G ∈
      weight_filtration_1 p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := support_exponent_sum_bound hG hα
    have hP := prod_pow_mem_weight_filtration_1 (p := p) Finset.univ
      (fun l => (X (exists_geometric_bound_of_generators (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        Pol_101 K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => initial_weight_membership (p := p) hn _
    have hX := pow_mem_weight_filtration_4 (initial_weight_membership (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have h_loc_19477 := mul_mem_weight_filtration_add_2 hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (mem_weight_filtration_mono_2 h_loc_19477 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine mem_weight_filtration_mono_2 (pow_mem_weight_filtration_4 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, prime_power_ratio_cancel_1 hn, one_mul]

end scalar_tower_polynomial_relation_condition

private theorem scaled_sum_of_mul_eq_one {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := support_exponent_sum_bound hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def extend_atlas_indices {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : Pol_101 K fun _ : ζ => n) :
    Pol_101 K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : RelationTerm (fun _ : ζ => n) => X (exists_geometric_bound_of_generators (.inl w.1.1) w.1.2 w.2)) R

private theorem eval_atlas_extension {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : WittCoordinateLift p (ζ ⊕ Option Φ) S) (R : Pol_101 K fun _ : ζ => n) :
    ev K _ z (extend_atlas_indices (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem atlas_extension_mem {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : Pol_101 K fun _ : ζ => n} (hR : R ∈ weight_filtration_1 p _ K 1 γ) :
    extend_atlas_indices (Φ := Φ) K R ∈ weight_filtration_1 p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine atlas_filtration_bound _ (fun w => ?_) hR
  have e : exists_monic_division_degree_bound p (exists_geometric_bound_of_generators (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = exists_monic_division_degree_bound p w := by
    simp only [exists_monic_division_degree_bound, exists_geometric_bound_of_generators]
  rw [← e]
  exact variable_mem_weight_filtration_const_two _

section h_arg_9535
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : LaurentExponentData Φ η ψ ζ)

private def singleton_derivation_family {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def eval_laurent_term {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * singleton_derivation_family y μ.2

private def indexed_coordinate_expression {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  eval_laurent_term y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def inverse_coordinate_family {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (eval_laurent_term y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem map_laurent_monomial {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (singleton_derivation_family y e) = singleton_derivation_family (fun l => φ (y l)) e := by
  simp only [singleton_derivation_family, map_prod, map_mul, map_pow]

private theorem map_laurent_eval {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (eval_laurent_term y μ) = eval_laurent_term (fun l => φ (y l)) μ := by
  simp only [eval_laurent_term, map_mul, map_laurent_monomial]

private theorem map_coordinate_expression {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (indexed_coordinate_expression 𝒞 b D y f) = indexed_coordinate_expression 𝒞 b D (fun l => φ (y l)) f := by
  simp only [indexed_coordinate_expression, map_mul, map_pow, map_laurent_eval]

private theorem map_inverse_coordinates {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (inverse_coordinate_family 𝒞 inv y f i) = inverse_coordinate_family 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [inverse_coordinate_family, h, map_laurent_eval]
  · simp [inverse_coordinate_family]
  · simp [inverse_coordinate_family]

private theorem eval_laurent_units_eq_prod {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    singleton_derivation_family (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem indexed_expression_eq_unit_relation {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    indexed_coordinate_expression 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.eval_unit_relation b D v u f := by
  simp only [indexed_coordinate_expression, eval_laurent_term, eval_laurent_units_eq_prod, Sum.elim_inl, LaurentExponentData.eval_unit_relation, LaurentExponentData.local_exponent_sum_sub_correction,
    eval_laurent_term_1]

private theorem inverse_family_eq_unit_assignment {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    inverse_coordinate_family 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.unit_coordinate_assignment inv v u f := by
  have hm : eval_laurent_term (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      eval_laurent_term_1 v u :=
    funext fun μ => by simp only [eval_laurent_term, eval_laurent_units_eq_prod, Sum.elim_inl, eval_laurent_term_1]
  funext i
  rcases i with i | o
  · simp only [inverse_coordinate_family, LaurentExponentData.unit_coordinate_assignment, LaurentExponentData.eval2_pderiv_sum_smul_map, Sum.elim_inl, hm]
  · simp only [inverse_coordinate_family, LaurentExponentData.unit_coordinate_assignment, Sum.elim_inr, Sum.elim_inl]

end h_arg_9535

private theorem witt_condition_base_change {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : graded_configuration_bound I c) :
    graded_configuration_bound I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem configuration_base_change {γ Φ : Type} {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : projective_ideal_condition 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (padic_matrix_set_transform p)} (hc : graded_configuration_bound I c) {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    {T : WittCoordinateLift p (Fin s) S} {Θ : WittVector p S} {v : WittCoordinateLift p Φ S} (h : WittCoordinatePoint 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (witt_condition_base_change (WittVector.map (algebraMap (padic_matrix_set_transform p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem witt_coeff_zero_mul_pow {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeff_zero_eq_of_truncate_eq {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem arithmetic_polynomial_integrality_holds : arithmetic_polynomial_integrality := by
  intro hComp h_mem_389 γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc h_le_6322
  classical
  obtain ⟨m, h_arg_4483, hF, hA, PeriodUniformization, h_loc_1304, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : projective_ideal_condition 𝓜 I := hV.1
  have tan_101 : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold witt_evaluation_witness_condition at h_le_6322
  choose Q hQ using fun i => h_le_6322 (h_arg_4483 i) (PeriodUniformization i) (h_loc_1304 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : AnalyticCoordinateData (padic_matrix_set_transform p) n Φ := ∑ j, constant_degree_atlas hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let configuration_set : ψ × Φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, homogenized_polynomial_substitution (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      extend_atlas_indices (Φ := Φ) (padic_matrix_set_transform p) (R j f.1) ^ b
  have hPdeg : P ∈ weight_filtration_1 p (fun _ : Φ => n) (padic_matrix_set_transform p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2
      (constant_degree_pow_mem hn (Γ j) (2 * g) (hrep j).2.2.1) (pow_mem_weight_filtration_4 (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have h_loc_23105 : ∀ f, configuration_set f ∈
      weight_filtration_1 p (fun _ : ζ ⊕ Option Φ => n) (padic_matrix_set_transform p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2
      (polynomial_substitution_mem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (pow_mem_weight_filtration_4 (atlas_extension_mem (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have h_loc_6106 : ∀ {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (v : WittCoordinateLift p Φ S), ev (padic_matrix_set_transform p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, eval_nested_witt_polynomial]
  have h_loc_1952 : ∀ i, ev (padic_matrix_set_transform p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [h_loc_6106, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow tan_101, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h_ne_zero_453 : ∀ i, ev (padic_matrix_set_transform p) _ (vr i) P ≠ 0 := fun i => by
    rw [h_loc_1952]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have trace_bound_of_entry_bounds : ∀ (Ω' : Type) [Field Ω'] [Algebra (padic_matrix_set_transform p) Ω'] (v' : WittCoordinateLift p Φ Ω') (i : Fin m)
      (χ : h_arg_4483 i →ₐ[padic_matrix_set_transform p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : h_arg_4483 i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have h_ne_107 : local_polynomial_condition 𝓜 p n c P := by
    intro Ω' _ _ T' scale_eq_1 v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' scale_eq_1 v' hW hinj
    have hz : ev (padic_matrix_set_transform p) (fun _ : Φ => n) (WittCoordinateLift.map (χ : h_arg_4483 i →+* Ω') (vr i)) = ev (padic_matrix_set_transform p) _ v' :=
      ev_eq_of_truncate_eq fun l => trace_bound_of_entry_bounds Ω' v' i χ hχ l
    rw [← hz, ← map_coordinate_eval]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : h_arg_4483 i →+* Ω'))).2 (h_ne_zero_453 i)
  let U := exists_universal_support_polynomial p (fun _ : Φ ⊕ η ⊕ η => n) (padic_matrix_set_transform p)
  let Diff : ψ × Φ → AnalyticCoordinateData (padic_matrix_set_transform p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (padic_matrix_set_transform p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (indexed_coordinate_expression 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) _ (inverse_coordinate_family 𝒞 𝓜.inv U f) (configuration_set f)
  have h_loc_19796 : ∀ f {S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (Φ ⊕ η ⊕ η) S),
      ev (padic_matrix_set_transform p) _ x (Diff f) = ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) P -
        (indexed_coordinate_expression 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (padic_matrix_set_transform p) _ (inverse_coordinate_family 𝒞 𝓜.inv x f) (configuration_set f) := by
    intro f S _ _ x
    set φ := ev (padic_matrix_set_transform p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : AnalyticCoordinateData (padic_matrix_set_transform p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => truncate_eval_universal_witt (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := padic_matrix_set_transform p) x l
    have h1 : φ (ev (padic_matrix_set_transform p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) P := by
      rw [map_coordinate_eval]
      exact DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => hU (.inl l)) P
    have h2 : φ ((indexed_coordinate_expression 𝒞 b (2 * g) U f).coeff 0) = (indexed_coordinate_expression 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : AnalyticCoordinateData (padic_matrix_set_transform p) n (Φ ⊕ η ⊕ η) →+* S)
        (indexed_coordinate_expression 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, map_coordinate_expression]
      refine coeff_zero_eq_of_truncate_eq hn ?_
      rw [map_coordinate_expression 𝒞 (WittVector.truncate n), map_coordinate_expression 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (padic_matrix_set_transform p) _ (inverse_coordinate_family 𝒞 𝓜.inv U f) (configuration_set f)) =
        ev (padic_matrix_set_transform p) _ (inverse_coordinate_family 𝒞 𝓜.inv x f) (configuration_set f) := by
      rw [map_coordinate_eval]
      refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) (configuration_set f)
      change WittVector.truncate n (WittVector.map _ (inverse_coordinate_family 𝒞 𝓜.inv U f i)) = _
      rw [map_inverse_coordinates, map_inverse_coordinates 𝒞 (WittVector.truncate n),
        map_inverse_coordinates 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, h_ne_107, fun f => ⟨configuration_set f, h_loc_23105 f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (padic_matrix_set_transform p) Ω'] T' scale_eq_1 (v' : WittCoordinateLift p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), WittCoordinatePoint 𝓜 p c T' scale_eq_1 v' →
      Function.Injective (ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T') → ev (padic_matrix_set_transform p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' scale_eq_1 v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' scale_eq_1 v' hW' hinj
    let _ : Algebra (h_arg_4483 i) Ω' := (χ : h_arg_4483 i →+* Ω').toAlgebra
    have : IsScalarTower (padic_matrix_set_transform p) (h_arg_4483 i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (padic_matrix_set_transform p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (padic_matrix_set_transform p) _ (Sum.elim (WittCoordinateLift.map (algebraMap (h_arg_4483 i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine ev_eq_of_truncate_eq fun l => ?_
      rcases l with l | l
      · exact (trace_bound_of_entry_bounds Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, h_loc_19796, sub_eq_zero, indexed_expression_eq_unit_relation, inverse_family_eq_unit_assignment]
    simp only [Sum.elim_inl]
    have h_loc_22328 : ∀ l, (WittCoordinateLift.map (algebraMap (h_arg_4483 i) Ω') (vr i) l).coeff 0 =
        algebraMap (h_arg_4483 i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (WittCoordinateLift.map (algebraMap (h_arg_4483 i) Ω') (vr i) f.2).coeff 0 *
        (WittCoordinateLift.map (algebraMap (h_arg_4483 i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [h_loc_22328, h_loc_22328, ← map_mul, configuration_base_change hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (WittCoordinateLift.map (algebraMap (h_arg_4483 i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (h_arg_4483 i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [h_loc_22328]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [h_loc_6106, LaurentExponentData.eval_unit_relation, witt_coeff_zero_mul_pow]
    simp only [configuration_set, map_sum, map_mul, map_pow, eval_polynomial_substitution_1, eval_atlas_extension, Finset.mul_sum,
      LaurentExponentData.unit_coordinate_assignment, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      scaled_sum_of_mul_eq_one (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (padic_matrix_set_transform p) _ (WittCoordinateLift.map (algebraMap (h_arg_4483 j) Ω') (vr j)) (Q j) =
          algebraMap (h_arg_4483 j) Ω' (ev (padic_matrix_set_transform p) _ (vr j) (Q j)) :=
        (map_coordinate_eval (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (h_arg_4483 j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', padic_coordinate_eval]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow tan_101, zero_mul, zero_mul]
  have hz := h_mem_389 γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [h_loc_19796, sub_eq_zero, indexed_expression_eq_unit_relation, inverse_family_eq_unit_assignment] at hz
  simp only [Sum.elim_inl] at hz
  rw [padic_coordinate_eval]
  exact hz

end w_arith.V.CoprimeSumHypotheses
