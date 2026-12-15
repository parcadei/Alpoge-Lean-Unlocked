module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

variable {ι : Type}

theorem sum_option_exponents (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem degree_eq_sum_2 (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem prod_scaled_powers_1 {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem aeval_monomial_dehomogenized {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), sum_option_exponents]
  simp only [hx, prod_scaled_powers_1]
  ring

theorem aeval_homogeneous_monomial_sum {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aeval_monomial_dehomogenized x t hx, he a ha]

theorem total_degree_monomial_sum_le {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem coeff_monomial_sum_of_inj_on {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb eva_108
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) eva_108
  · exact fun h => absurd ha h

theorem coeff_monomial_sum_zero_or_exists {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, coeff_monomial_sum_of_inj_on he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def paired_exponent (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem neg_iterated_integral_identity (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (paired_exponent k a) (F.coeff a) := rfl

theorem paired_exponent_some (k : ℕ) (a : ι →₀ ℕ) : (paired_exponent k a).some = a := by
  ext l
  simp [paired_exponent, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem paired_exponent_none (k : ℕ) (a : ι →₀ ℕ) : paired_exponent k a none = k - a.degree := by
  rw [paired_exponent, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem paired_exponent_injective (k : ℕ) : Function.Injective (paired_exponent (ι := ι) k) := fun a b h => by
  rw [← paired_exponent_some k a, h, paired_exponent_some]

theorem paired_exponent_degree_1 (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((paired_exponent k a).sum fun _ n => n) = k := by
  rw [sum_option_exponents, paired_exponent_none, paired_exponent_some, degree_eq_sum_2]
  omega

theorem support_degree_of_homogeneous {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem inj_on_support_drop_homogeneous_coordinate {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := support_degree_of_homogeneous hH (Finset.mem_coe.1 hd)
  have e₂ := support_degree_of_homogeneous hH (Finset.mem_coe.1 hd')
  rw [sum_option_exponents, h] at e₁
  rw [sum_option_exponents] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def exists_nonzero_integer_specialization (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem aeval_integer_cast {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_support_estimate_5 : polynomial_coordinate_conclusion := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [neg_iterated_integral_identity]
    exact total_degree_monomial_sum_le _ fun a ha => (paired_exponent_degree_1 k ((le_totalDegree ha).trans hF)).le
  · rw [neg_iterated_integral_identity]
    rcases coeff_monomial_sum_zero_or_exists (e := paired_exponent k) (fun _ _ _ _ h => paired_exponent_injective k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [neg_iterated_integral_identity, aeval_homogeneous_monomial_sum x t hx k F.support (paired_exponent k) (fun a => F.coeff a)
      fun a ha => paired_exponent_degree_1 k ((le_totalDegree ha).trans hF)]
    simp only [paired_exponent_some]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J blo_104 h_ne_zero_173 h_loc_18302 h_le_1859 hx0 hx exi_115
    obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := h_le_1859
    have hinj := inj_on_support_drop_homogeneous_coordinate h_loc_18302
    unfold w_arith.exists_symplectic_action_with_shift.Core.Bou_100 has_negligible_height
    refine ⟨exists_nonzero_integer_specialization H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 h_ne_zero_173
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (exists_nonzero_integer_specialization H).coeff d.some = H.coeff d from
        coeff_monomial_sum_of_inj_on hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine total_degree_monomial_sum_le _ fun d hd => ?_
      have h := support_degree_of_homogeneous h_loc_18302 hd
      rw [sum_option_exponents] at h
      omega
    · rcases (show (exists_nonzero_integer_specialization H).coeff a = 0 ∨ ∃ d, (exists_nonzero_integer_specialization H).coeff a = H.coeff d from
        coeff_monomial_sum_zero_or_exists hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [derivation_finset_prod, blo_104]
      · rw [h]
        exact hcoeff d
    · have key := aeval_homogeneous_monomial_sum (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => support_degree_of_homogeneous h_loc_18302 hd
      rw [← H.as_sum, aeval_integer_cast, exi_115, Int.cast_zero] at key
      have h_loc_24277 : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left h_loc_24277

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
