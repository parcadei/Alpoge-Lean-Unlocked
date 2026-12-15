import P.TrivialPolynomialReduction_M00775
import P.RankPreservingEvaluationBound_M59446
import P.ExistsUniformTraceBound_M44118
import P.WeightSingle_M29515

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory

private abbrev relation_subalgebra (K : Type) [Field K] {r n : ℕ} (S : Set (RelationTerm (exponent_vector r n))) :
    Subalgebra K (Pol_101 (Pol_101 K (exponent_vector r n)) (exponent_vector r n)) :=
  (MvPolynomial.mapAlgHom (σ := RelationTerm (exponent_vector r n)) (supported K S).val).range

private theorem exponent_vector_variable_mem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (RelationTerm (exponent_vector r n))}
    (hS : TrivialPolynomialReduction S) {u : RelationTerm (exponent_vector r n)} (hu : u ∈ S) :
    eventually_distance_bound_of_rationality p (exponent_vector r n) K (X u) ∈ relation_subalgebra K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ relation_subalgebra K S := fun t ht =>
    ⟨C ⟨X t, variable_mem_supported ht⟩, by simp⟩
  have hX : ∀ t, (X t : Pol_101 (Pol_101 K (exponent_vector r n)) (exponent_vector r n)) ∈ relation_subalgebra K S :=
      fun t => ⟨X t, by simp⟩
  have hc : compare_local_sections p K u ∈ relation_subalgebra K S :=
    local_section_mem u (relation_subalgebra K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : eventually_distance_bound_of_rationality p (exponent_vector r n) K (X u) = compare_local_sections p K u + C (X u) + X u := by rw [compare_local_sections]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem prime_field_polynomial_criterion_1 : trivial_reduction_polynomial_relation_condition := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (relation_subalgebra K S).comap (eventually_distance_bound_of_rationality p (exponent_vector r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact exponent_vector_variable_mem p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = eventually_distance_bound_of_rationality p (exponent_vector r n) K F := hG
  change ((eventually_distance_bound_of_rationality p (exponent_vector r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem coeff_kill_compl {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have eva_108 : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [eva_108]
  | add G H hG hH => simp [hG, hH]

private theorem weight_map_domain_2 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem sum_prime_powers_eq_refinement (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : Mat_100 dep) :
    weight (fun v : RelationTerm dep => p ^ v.1.2) a = ∑ l, exists_ring_maps_with_nilpotent_images p a l := by
  simp only [exists_ring_maps_with_nilpotent_images, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_eq_of_relation (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : Mat_100 dep}
    (h : exists_ring_maps_with_nilpotent_images p b = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p c) :
    weight (fun v : RelationTerm dep => p ^ v.1.2) b =
      weight (fun v : RelationTerm dep => p ^ v.1.2) a + weight (fun v : RelationTerm dep => p ^ v.1.2) c := by
  rw [sum_prime_powers_eq_refinement, sum_prime_powers_eq_refinement, sum_prime_powers_eq_refinement, h, ← Finset.sum_add_distrib]
  rfl

private theorem prime_power_le_coordinate_weight (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : Mat_100 dep}
    {u : RelationTerm dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ exists_ring_maps_with_nilpotent_images p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : RelationTerm dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [exists_ring_maps_with_nilpotent_images] using h

private theorem relation_weight_single (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : RelationTerm dep) (l : ι) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [exists_ring_maps_with_nilpotent_images, weight_single]

private theorem valuation_weight_add_1 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : Mat_100 dep} {v : RelationTerm dep} (ha : a ∈ (D p K I (X v)).support) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v 1) = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p I := by
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def complement_variable_hom (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (RelationTerm dep)) :
    Pol_101 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (Pol_101 K dep) :=
  ((killCompl (R := Pol_101 K dep) Subtype.val_injective).restrictScalars K).comp (eventually_distance_bound_of_rationality p dep K)

private theorem coeff_complement_variable_hom {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (RelationTerm dep)) (Q : Pol_101 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (complement_variable_hom p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_kill_compl _ _ _

theorem exists_triangular_substitution_of_reduction : polynomial_degree_condition_9 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨complement_variable_hom p K S, ⟨fun v wed_100 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeff_complement_variable_hom S⟩
  · have h_mem_1658 : v ∈ S := by
      by_contra h
      exact wed_100 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_complement_variable_hom, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, degree_zero_1]
      rfl
    · by_contra eva_108
      obtain ⟨a, ha⟩ := ne_zero_iff.1 eva_108
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (valuation_weight_add_1 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := prime_power_le_coordinate_weight p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [relation_weight_single, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h_mem_1658 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_complement_variable_hom] at hβ
    rw [← weight_map_domain_2]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (relation_derivative_variable (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (Pol_101 K (exponent_vector r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_eq_of_relation p (valuation_weight_add_1 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constant_coeff_atlas_polynomial, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : RelationTerm (exponent_vector r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_complement_variable_hom] at ha
    obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support ha
    rw [← weight_map_domain_2, ← weight_eq_of_relation p e]
    exact hQ b hb

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem supported_erase_of_exponent_zero {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem prime_mul_weight_le {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : RelationTerm (exponent_vector r n)} (wed_100 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * exists_monic_division_degree_bound p v ≤ exists_monic_division_degree_bound p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [exists_monic_division_degree_bound, exponent_vector, wed_100, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem term_weight_le_monomial_weight {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : RelationTerm (exponent_vector r n)} {a : Mat_100 (exponent_vector r n)}
    (ha : a y ≠ 0) : exists_monic_division_degree_bound p y ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := by
  have h := support_partial_degree_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, MultivariatePolynomialCoefficients.weight_single_1] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := MultivariatePolynomialCoefficients.unit_weight_nonneg (p := p) (a.erase y)
  have h3 := monic_division_degree_bound_pos (p := p) y
  nlinarith

theorem polynomial_coefficient_condition_proof : polynomial_lifting_of_relation_hypotheses := by
  intro aev_100 dvd two ext pow h_loc_24892 h_arg_12787 local_test_mul_left p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_le_5759 he hp h_loc_14297
  classical
  by_contra hnot
  let M : Submonoid (Pol_101 K (exponent_vector r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (polynomial_threshold_ideal p (c + 2 * δ) Q : Set (Pol_101 K (exponent_vector r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_loc_19113 => hnot ⟨x, hx, h_loc_19113.2, h_loc_19113.1⟩
  obtain ⟨q, hq, h_le_8361, h_loc_19743⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h_loc_19743 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hlo_118, hRS, h_arg_6715, h_loc_23105⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_le_5759 he h_loc_14297
  have h_loc_6295 : weighted_ideal_condition p q (ρ * δ) R := by
    refine h_loc_24892 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ h_arg_6715
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_le_8361
  have h_loc_14013 : R ∈ weight_filtration_1 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have commutator_of_weight_vector : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_loc_747 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast commutator_of_weight_vector
    exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_loc_23105 a ha).trans h_loc_747
  obtain ⟨F, h_irred_44, hne_107, h_arg_1169⟩ := h_arg_12787 p K r (m + 1) q R (ρ * δ) hq hlo_118 h_loc_14013 h_loc_6295
  have hF0 : F ≠ 0 := h_irred_44.ne_zero
  have h_mem_2241 : F ∈ supported K S := dvd _ K S F R hlo_118 hRS hne_107
  have eva_108 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_mem_542 : F ∈ q := by
    obtain ⟨a, ha⟩ := eva_108
    have h := h_arg_1169 a ha 0 (by
      rw [MultivariatePolynomialCoefficients.adjoint_degree_zero]
      exact div_nonneg (MultivariatePolynomialCoefficients.unit_weight_nonneg a) hp0.le)
    rwa [degree_zero_1, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h_mem_542 (supported_erase_of_exponent_zero h_mem_2241 h))
  obtain ⟨v, height_cons_one_le_sum, hne_106⟩ := local_test_mul_left p K r (m + 1) F h_irred_44
  set G := D p K (Finsupp.single v 1) F with hG
  have h_loc_17015 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) = exists_monic_division_degree_bound p v := by
    rw [MultivariatePolynomialCoefficients.weight_single_1, Nat.cast_one, one_mul]
  have h_lt_377 : G ∈ q := by
    refine h_arg_1169 a ha _ ?_
    rw [h_loc_17015, le_div_iff₀ hp0, mul_comm]
    exact (prime_mul_weight_le height_cons_one_le_sum hy).trans (term_weight_le_monomial_weight hay)
  have h_le_6322 : G ∈ supported K S := aev_100 p K r (m + 1) S hS _ F h_mem_2241
  have h_loc_23403 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' eva_108 (finrank_adjoin_le_card_of_galois_labels p 1)
    have h_le_3971 : F ∈ weight_filtration_1 p _ K 1 (F.support.sup' eva_108 (finrank_adjoin_le_card_of_galois_labels p 1)) :=
      mem_iff_support_weight_le.2 fun b hb => Finset.le_sup' (finrank_adjoin_le_card_of_galois_labels p 1) hb
    have hlo_167 := derivative_mem_weight_filtration_2 (Finsupp.single v 1) h_le_3971
    have h_ne_zero_173 : H ≠ 0 := by
      rintro rfl
      exact hne_106 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_ne_zero_173)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * exists_monic_division_degree_bound p u) F H a₁ ha₁ b hb).2
    change finrank_adjoin_le_card_of_galois_labels p 1 a₁ + finrank_adjoin_le_card_of_galois_labels p 1 b ≤ finrank_adjoin_le_card_of_galois_labels p 1 d at hle
    rw [← hH] at hd
    have h_le_4336 := mem_iff_support_weight_le.1 hlo_167 d hd
    rw [h_loc_17015, ht] at h_le_4336
    have := MultivariatePolynomialCoefficients.unit_weight_nonneg (p := p) b
    have := monic_division_degree_bound_pos (p := p) v
    linarith
  obtain ⟨H, h_loc_21825, h_ne_zero_173, h_mem_412⟩ := two _ K S y F G h_irred_44 h_mem_2241 h_le_6322 h_loc_23403
  have h_le_2500 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h_mem_542, h_lt_377⟩)) h_loc_21825
  exact h_ne_zero_173 (hout H h_le_2500 h_mem_412)

end w_arith.MultivariatePolynomialCoefficients

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private def nonzero_relation_term_equiv (r m : ℕ) :
    ({v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}ᶜ : Set (RelationTerm (exponent_vector r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [exponent_vector] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [exponent_vector]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, wed_100⟩ := v
    have h₂ : j ≠ 0 := wed_100
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_nonzero_relation_terms (r m : ℕ) :
    ({v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}ᶜ : Set (RelationTerm (exponent_vector r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (nonzero_relation_term_equiv r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem trivial_reduction_zero_terms (r m : ℕ) : TrivialPolynomialReduction {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0} := by
  intro v wed_100 u _ hu
  simp only [Set.mem_ofPred_eq] at wed_100 ⊢
  omega

private theorem trivial_reduction_erase_max {r m : ℕ} {S : Set (RelationTerm (exponent_vector r (m + 1)))} (hS : TrivialPolynomialReduction S)
    {y : RelationTerm (exponent_vector r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        TrivialPolynomialReduction (S \ {y}) := by
  intro v wed_100 u hu₁ hu₂
  refine ⟨hS v wed_100.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨wed_100.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact wed_100.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem weight_filtration_shift_bound (h_loc_14014 : trivial_reduction_polynomial_lifting_condition) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : Pol_101 K (exponent_vector r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weight_filtration_1 p _ K 1 γ)
        (hδ : 0 < δ)
    (h_le_5759 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (RelationTerm (exponent_vector r (m + 1)))) (c : ℝ), TrivialPolynomialReduction S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → ideal_relation_condition (polynomial_threshold_ideal p c Q) S →
      ideal_relation_condition (polynomial_threshold_ideal p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_loc_24781
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_loc_24781
  | succ n ih =>
    intro S c hS hsub hn hc h_loc_24781
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have eva_108 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr eva_108)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_loc_2442 : ∀ v ∈ S \ {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v wed_100 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr wed_100)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have exists_square_parameter_configuration := h_loc_14014 p K r m S y Q c γ δ e hS hy0 hγ hδ h_le_5759 he hpk h_loc_24781
    have h_loc_14249 := Set.ncard_add_ncard_compl S
    have h_loc_11129 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_lt_1189 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (trivial_reduction_erase_max hS hy0 h_loc_2442)
      (fun v wed_100 => ⟨hsub wed_100, by rintro rfl; exact hy0 wed_100⟩) hn' (by omega) exists_square_parameter_configuration
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem polynomial_relation_bound_holds : elimination_of_ratio_multiplier_and_lifting := by
  intro ten_101 h_loc_14014 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_le_5759 he hp
  have hstart : ideal_relation_condition (polynomial_threshold_ideal p 0 Q) (Set.univ : Set (RelationTerm (exponent_vector r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [finrank_adjoin_le_card_of_galois_labels], by rw [degree_zero_1]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_loc_24781 := weight_filtration_shift_bound h_loc_14014 p K r m Q γ δ e hγ hδ h_le_5759 he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_nonzero_relation_terms]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, exists_weighted_homogeneous_monic_relation⟩ :=
    ten_101 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (trivial_reduction_zero_terms r m) hγ hδ h_le_5759 he h_loc_24781
  rw [ncard_nonzero_relation_terms] at exists_weighted_homogeneous_monic_relation
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, exists_weighted_homogeneous_monic_relation⟩

end w_arith.MultivariatePolynomialCoefficients

end

end
