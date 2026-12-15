module

public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Finset

private def map_mv_polynomial_coefficients {M A B : Type} [CommSemiring A] [CommSemiring B] (F : A → B) (q : MvPolynomial M A) :
    MvPolynomial M B :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (F (q.coeff β))

private lemma coeff_map_coefficients {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B} (hF : F 0 = 0)
    (q : MvPolynomial M A) (β : M →₀ ℕ) : (map_mv_polynomial_coefficients F q).coeff β = F (q.coeff β) := by
  classical
  rw [map_mv_polynomial_coefficients, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hF]

private lemma coeff_var_pow_mul {M A : Type} [CommSemiring A] (q : MvPolynomial M A) (i : M) (e : ℕ)
    (β : M →₀ ℕ) : (MvPolynomial.X i ^ e * q).coeff β =
      if Finsupp.single i e ≤ β then q.coeff (β - Finsupp.single i e) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]

private lemma coeff_pow_mul_map_coefficients {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B}
    (hF : F 0 = 0) (q : MvPolynomial M A) (i : M) (e : ℕ) (β : M →₀ ℕ) :
    (MvPolynomial.X i ^ e * map_mv_polynomial_coefficients F q).coeff β = F ((MvPolynomial.X i ^ e * q).coeff β) := by
  rw [coeff_var_pow_mul, coeff_var_pow_mul]
  split_ifs
  · exact coeff_map_coefficients hF _ _
  · exact hF.symm

section MarkedSubalgebraFamily
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P} (𝒪 : MarkedSubalgebraFamily Y)

private def series_coordinate_condition (q : 𝓑.sta_100 ⊕ ι) (f : Y.E) (s : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt q), 𝒪.exists_etale_chart_auxiliary q ⟨f, h⟩ = s

private def exists_eval_sub_eq_sum (q : 𝓑.sta_100 ⊕ ι) (f : Y.E) : PowerSeries P.L := PowerSeries.mk fun t => 𝒪.coeff q t f

variable {𝒪} {q : 𝓑.sta_100 ⊕ ι} {f g : Y.E} {s u : PowerSeries P.L}

private lemma series_coordinate_of_mem (h : f ∈ 𝒪.O (𝒪.pt q)) : series_coordinate_condition 𝒪 q f (exists_eval_sub_eq_sum 𝒪 q f) := by
  refine ⟨h, PowerSeries.ext fun t => ?_⟩
  simp [exists_eval_sub_eq_sum, MarkedSubalgebraFamily.coeff, h]

private lemma series_coordinate_condition.pow_mul_mem_of_span_mul_le (h : series_coordinate_condition 𝒪 q f s) : f ∈ 𝒪.O (𝒪.pt q) := h.1

private lemma series_coordinate_condition.coeff (h : series_coordinate_condition 𝒪 q f s) (t : ℕ) : 𝒪.coeff q t f = PowerSeries.coeff t s := by
  obtain ⟨hf, rfl⟩ := h
  simp [MarkedSubalgebraFamily.coeff, hf]

private lemma series_coordinate_condition.plane_interpolation_bound (h : series_coordinate_condition 𝒪 q f s) (h' : series_coordinate_condition 𝒪 q f u) : s = u := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hf', rfl⟩ := h'
  rfl

private lemma series_coordinate_condition.add (h : series_coordinate_condition 𝒪 q f s) (h' : series_coordinate_condition 𝒪 q g u) : series_coordinate_condition 𝒪 q (f + g) (s + u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨add_mem hf hg, by rw [← map_add]; rfl⟩

private lemma series_coordinate_condition.fg_adjoin_and_is_transcendence_basis (h : series_coordinate_condition 𝒪 q f s) (h' : series_coordinate_condition 𝒪 q g u) : series_coordinate_condition 𝒪 q (f - g) (s - u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨sub_mem hf hg, by rw [← map_sub]; rfl⟩

private lemma series_coordinate_condition.mul (h : series_coordinate_condition 𝒪 q f s) (h' : series_coordinate_condition 𝒪 q g u) : series_coordinate_condition 𝒪 q (f * g) (s * u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨mul_mem hf hg, by rw [← map_mul]; rfl⟩

private lemma series_coordinate_condition.smul (c : P.L) (h : series_coordinate_condition 𝒪 q f s) : series_coordinate_condition 𝒪 q (c • f) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hf c, by rw [← map_smul]; rfl⟩

private lemma series_coordinate_condition.pow (h : series_coordinate_condition 𝒪 q f s) (n : ℕ) : series_coordinate_condition 𝒪 q (f ^ n) (s ^ n) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨pow_mem hf n, by rw [← map_pow]; rfl⟩

private lemma series_coordinate_const (c : P.L) : series_coordinate_condition 𝒪 q (algebraMap P.L Y.E c) (PowerSeries.C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, by
    rw [show (⟨algebraMap P.L Y.E c, _⟩ : 𝒪.O (𝒪.pt q)) = algebraMap P.L _ c from rfl, AlgHom.commutes]; rfl⟩

private lemma series_coordinate_zero : series_coordinate_condition 𝒪 q 0 0 := by
  simpa using series_coordinate_const (𝒪 := 𝒪) (q := q) 0

private lemma series_coordinate_condition_sum {A : Type} (S : Finset A) (F : A → Y.E) (G : A → PowerSeries P.L)
    (h : ∀ a ∈ S, series_coordinate_condition 𝒪 q (F a) (G a)) : series_coordinate_condition 𝒪 q (∑ a ∈ S, F a) (∑ a ∈ S, G a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using series_coordinate_zero
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma power_series_coordinate : series_coordinate_condition 𝒪 q (Y.exists_bounded_homogeneous_reduction q) PowerSeries.X := ⟨𝒪.coord_mem_local_ring q, 𝒪.prime_series_eq_x q⟩

private lemma series_coeff_zero (t : ℕ) : 𝒪.coeff q t 0 = 0 := by
  rw [series_coordinate_zero.coeff, map_zero]

private lemma rat_smul_rat_func (c : ℚ) (y : Y.E) : c • y = (c : P.L) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

end MarkedSubalgebraFamily

private lemma infinite_place_log_sum {A : Type} [AddCommMonoid A] (G : ℕ → A) (k m n : ℕ) (hn : m < n) :
    ∑ j ∈ range n, (if k + 1 + j ≤ m then G (k + 1 + j) else 0) =
      ∑ a ∈ range (m + 1), if k + 1 ≤ a then G a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (range n).filter (fun j => k + 1 + j ≤ m) = range (m + 1 - (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range (m + 1)).filter (fun a => k + 1 ≤ a) = Ico (k + 1) (m + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

private lemma truncated_taylor_coeff_sum {L : Type} [Field L] (T : ℕ → PowerSeries L) (m t : ℕ) :
    PowerSeries.coeff t (∑ a ∈ range (m + 1), ((a.factorial : L)⁻¹) • (PowerSeries.X ^ (m - a) * T a)) =
      ∑ a ∈ range (m + 1),
        (a.factorial : L)⁻¹ * if m - a ≤ t then PowerSeries.coeff (t - (m - a)) (T a) else 0 := by
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]

private lemma coeff_mul_constant {M L : Type} [CommSemiring L] (q : MvPolynomial M L) (a : L) (β : M →₀ ℕ) :
    (q * MvPolynomial.C a).coeff β = q.coeff β * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma variable_series_coeff_formula {M L : Type} [Field L] [CharZero L] (Φ : PowerSeries (MvPolynomial M L)) (i : M)
    (e m : ℕ) (β : M →₀ ℕ) : (PowerSeries.coeff m (Φ * scalar_power_series (MvPolynomial.X i) e)).coeff β =
      if e ≤ m then (e.factorial : L)⁻¹ * (MvPolynomial.X i ^ e * PowerSeries.coeff (m - e) Φ).coeff β else 0 := by
  rw [scalar_power_series, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [PowerSeries.coeff_mul_C, mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, Rat.smul_def]
    push_cast
    rfl
  · simp

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι M : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P} {𝒪 : MarkedSubalgebraFamily Y}

private lemma coeff_series_eq_sum (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (i : M) (w : Y.E)
    (h : ψ = parameter_series (MvPolynomial.X i * MvPolynomial.C w) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    (PowerSeries.coeff m ψ).coeff β = ∑ a ∈ range (m + 1),
      ((a.factorial : ℚ)⁻¹) • (w ^ a * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [parameter_series, PowerSeries.coeff_mk, smul_mul_assoc, MvPolynomial.coeff_smul, mul_pow, ← MvPolynomial.C_pow,
    mul_comm (MvPolynomial.X i ^ a), mul_assoc, MvPolynomial.coeff_C_mul]

private lemma coeff_normalized_series (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (q : 𝓑.sta_100 ⊕ ι) (i : M)
    (h_loc_23822 : ∀ m β, (PowerSeries.coeff m Ξ).coeff β ∈ 𝒪.O (𝒪.pt q))
    (h : ψ = parameter_series (MvPolynomial.X i * MvPolynomial.C (Y.exists_bounded_homogeneous_reduction q)⁻¹) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    series_coordinate_condition 𝒪 q (Y.exists_bounded_homogeneous_reduction q ^ m * (PowerSeries.coeff m ψ).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        exists_eval_sub_eq_sum 𝒪 q ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β))) := by
  rw [coeff_series_eq_sum ψ Ξ i _ h, Finset.mul_sum]
  refine series_coordinate_condition_sum _ _ _ fun a ha => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hmem : (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β ∈ 𝒪.O (𝒪.pt q) := by
    rw [coeff_var_pow_mul]
    split_ifs
    exacts [h_loc_23822 _ _, zero_mem _]
  have e : Y.exists_bounded_homogeneous_reduction q ^ m * (((a.factorial : ℚ)⁻¹) • ((Y.exists_bounded_homogeneous_reduction q)⁻¹ ^ a *
      (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β)) = ((a.factorial : P.L)⁻¹) •
        (Y.exists_bounded_homogeneous_reduction q ^ (m - a) * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
    rw [rat_smul_rat_func, mul_smul_comm, pow_sub₀ _ (𝒪.homogeneous_reduction_ne_zero_1 q) ha', inv_pow, mul_assoc]
    push_cast
    rfl
  rw [e]
  exact ((power_series_coordinate.pow _).mul (series_coordinate_of_mem hmem)).smul _

end Expansion

section ParameterFamilyControl
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P}

private def marked_expansion_coefficient (𝒪 : MarkedSubalgebraFamily Y) (l : ι) (m n : ℕ) (f : Y.E) : P.L :=
  if n < m then 𝒪.coeff (.inr l) (m - 1 - n) (Y.exists_bounded_homogeneous_reduction (.inr l) ^ m * f) else 0

open Classical in
private def marked_family_value (𝒪 : MarkedSubalgebraFamily Y) (I : Finset ι) (m : ℕ) (f : Y.E) : P.L :=
  if h : f ≠ 0 ∧ ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, marked_expansion_coefficient 𝒪 l m n f • Y.coordinate_pow_mem_of_homogeneous_system l n
  then h.2.choose else 0

variable {𝒪 : MarkedSubalgebraFamily Y}

private lemma auxiliary_series_term_zero (l : ι) (m n : ℕ) : marked_expansion_coefficient 𝒪 l m n 0 = 0 := by
  simp [marked_expansion_coefficient, series_coeff_zero]

private lemma finset_operator_zero (I : Finset ι) (m : ℕ) : marked_family_value 𝒪 I m 0 = 0 := by
  simp [marked_family_value]

private lemma series_derivative_expansion (I : Finset ι) (m : ℕ) (f : Y.E)
    (h : ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, marked_expansion_coefficient 𝒪 l m n f • Y.coordinate_pow_mem_of_homogeneous_system l n) :
    f = algebraMap P.L Y.E (marked_family_value 𝒪 I m f) +
      ∑ l ∈ I, ∑ n ∈ range m, marked_expansion_coefficient 𝒪 l m n f • Y.coordinate_pow_mem_of_homogeneous_system l n := by
  by_cases hf : f = 0
  · subst hf
    simp [finset_operator_zero, auxiliary_series_term_zero]
  · rw [marked_family_value, dif_pos ⟨hf, h⟩]
    exact h.choose_spec

end ParameterFamilyControl


theorem intermediate_polynomial_series_identity : intermediate_polynomial_condition_28 := by
  intro h_loc_18133 h_le_5717 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  classical
  obtain ⟨hoff, hq, hx⟩ := h_le_5717 k K 𝓑 ι M P Y 𝒪 p
  obtain ⟨hrp, -, -, hlo_136⟩ := h_loc_18133 k K 𝓑 ι P Y 𝒪
  choose Ξ h_ne_zero_387 h_loc_23822 using hx
  have hS : ∀ i m β, series_coordinate_condition 𝒪 (.inr (p i)) (Y.exists_bounded_homogeneous_reduction (.inr (p i)) ^ m * (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        exists_eval_sub_eq_sum 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) :=
    fun i m β => coeff_normalized_series _ _ _ i (h_ne_zero_387 i) (h_loc_23822 i) m β
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ m β, (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β =
      algebraMap P.L Y.E (marked_family_value 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β)) +
        ∑ l, ∑ n ∈ range m, marked_expansion_coefficient 𝒪 (p l) m n ((PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β) •
          Y.coordinate_pow_mem_of_homogeneous_system (p l) n := by
    intro m β
    have := series_derivative_expansion (𝒪 := 𝒪) (univ.map p) m ((PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β) ?_
    · rwa [sum_map] at this
    obtain ⟨c, hc⟩ := hlo_136 (univ.map p) m _
      (fun v wed_100 => hoff m β v (fun j h => wed_100 ⟨_, h.symm⟩) (fun i h => wed_100 ⟨_, h.symm⟩)) (hq m β)
      (fun i hi => hoff m β _ (fun j h => by simpa using 𝒪.pt.injective h)
        (fun i' h => hi (by rw [Sum.inr.inj (𝒪.pt.injective h)]; exact mem_map_of_mem _ (mem_univ _))))
      (fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.mp hi; exact (hS i' m β).pow_mul_mem_of_span_mul_le)
    refine ⟨c, hc.trans ?_⟩
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun n hn => ?_
    simp [marked_expansion_coefficient, mem_range.mp hn]
  obtain ⟨κ, hκ⟩ : ∃ κ : PowerSeries (MvPolynomial M P.L), ∀ m β, (PowerSeries.coeff m κ).coeff β =
      marked_family_value 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β) :=
    ⟨PowerSeries.mk fun m => map_mv_polynomial_coefficients (marked_family_value 𝒪 (univ.map p) m) (PowerSeries.coeff m (Y.indexed_polynomial_series p)),
      fun m β => by rw [PowerSeries.coeff_mk, coeff_map_coefficients (finset_operator_zero _ _)]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ l n m β,
      (PowerSeries.coeff m (γ l n)).coeff β = marked_expansion_coefficient 𝒪 (p l) m n ((PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β) :=
    ⟨fun l n => PowerSeries.mk fun m => map_mv_polynomial_coefficients (marked_expansion_coefficient 𝒪 (p l) m n) (PowerSeries.coeff m (Y.indexed_polynomial_series p)),
      fun l n m β => by rw [PowerSeries.coeff_mk, coeff_map_coefficients (auxiliary_series_term_zero _ _ _)]⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ i j m e β,
      (MvPolynomial.X i ^ e * PowerSeries.coeff m (χ i j)).coeff β =
        𝒪.coeff (.inr (p i)) j ((MvPolynomial.X i ^ e * PowerSeries.coeff m (Ξ i)).coeff β) :=
    ⟨fun i j => PowerSeries.mk fun m => map_mv_polynomial_coefficients (𝒪.coeff (.inr (p i)) j) (PowerSeries.coeff m (Ξ i)),
      fun i j m e β => by rw [PowerSeries.coeff_mk, coeff_pow_mul_map_coefficients (series_coeff_zero _)]⟩
  refine ⟨κ, γ, χ, ⟨fun l n => ?_, fun m β => ?_⟩, ⟨?_, fun n i k => ?_, fun n i j => ?_⟩⟩
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    ext β
    rw [hγ, marked_expansion_coefficient, if_neg (by omega)]
    simp
  · simp only [hκ, hγ]
    exact parabolic_lie_automorphism_exp_of_nilpotent_ad m β
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.coeff 0 (Y.indexed_polynomial_series p) = 1 := by simp [GermEmbedding.indexed_polynomial_series, semilinear_degree_transfer]
    have hc : marked_family_value 𝒪 (univ.map p) 0 1 = 1 := by
      have h1 := series_derivative_expansion (𝒪 := 𝒪) (univ.map p) 0 1 ⟨1, by simp⟩
      simp only [range_zero, sum_empty, sum_const_zero, add_zero] at h1
      exact (algebraMap P.L Y.E).injective (by rw [← h1, map_one])
    ext β
    rw [hκ, h0, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hc
    · exact finset_operator_zero _ _
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    rw [hγ, map_sum, MvPolynomial.coeff_sum]
    simp only [variable_series_coeff_formula, hχ]
    refine Eq.trans ?_ ((infinite_place_log_sum (fun a => ((a.factorial : P.L)⁻¹) * 𝒪.coeff (.inr (p i)) (a - (k + 1))
      ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β)) k m n hm).symm.trans
        (sum_congr rfl fun j _ => by simp only [Nat.add_sub_cancel_left]))
    unfold marked_expansion_coefficient
    split_ifs with global_bound_of_local_estimates_1
    · rw [(hS i m β).coeff, truncated_taylor_coeff_sum]
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      split_ifs with h1 h2 h2
      · rw [exists_eval_sub_eq_sum, PowerSeries.coeff_mk, show m - 1 - k - (m - a) = a - (k + 1) by omega]
      · omega
      · omega
      · simp
    · exact (sum_eq_zero fun a ha => if_neg (by have := mem_range.mp ha; omega)).symm
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    have h_loc_506 : ((PowerSeries.coeff m) (if j = 0 then κ else 0)).coeff β =
        if j = 0 then marked_family_value 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β) else 0 := by
      split_ifs
      · exact hκ m β
      · simp
    rw [map_add, MvPolynomial.coeff_add, h_loc_506, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, PowerSeries.coeff_mul_C, coeff_mul_constant, hγ, variable_series_coeff_formula, hχ]
    set f := (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β with h_arg_5757
    set c := marked_family_value 𝒪 (univ.map p) m f with h_arg_12545
    set z := Y.exists_bounded_homogeneous_reduction (.inr (p i)) with h_arg_1171
    have hG : ∀ l k, k ∉ range m → marked_expansion_coefficient 𝒪 (p l) m k f = 0 := fun l k hk => by
      rw [marked_expansion_coefficient, if_neg (by simpa using hk)]
    have hsub : range m ⊆ range n := fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hm.le)
    have hsum : ∀ l, ∑ k ∈ range n, marked_expansion_coefficient 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
        (Y.indexed_field_coefficient (p l) k (p i)) = ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
          (Y.indexed_field_coefficient (p l) k (p i)) := fun l =>
      (sum_subset hsub fun k _ hk => by rw [hG l k hk, zero_mul]).symm
    simp only [hsum]
    rw [← sum_filter, show (range n).filter (fun e => e ≤ m) = range (m + 1) by
      ext e; simp only [mem_filter, mem_range]; omega]
    have hg := (series_coordinate_const (𝒪 := 𝒪) (q := .inr (p i)) c).add (series_coordinate_condition_sum univ
      (fun l => ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p l) m k f • Y.indexed_field_coefficient (p l) k (p i)) _
      fun l _ => series_coordinate_condition_sum _ _ _ fun k _ => (series_coordinate_of_mem (hrp _ _ _)).smul (marked_expansion_coefficient 𝒪 (p l) m k f))
    have hgf : algebraMap P.L Y.E c + ∑ l, ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p l) m k f •
        Y.indexed_field_coefficient (p l) k (p i) = f - ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p i) m k f • z⁻¹ ^ (k + 1) := by
      have hf := parabolic_lie_automorphism_exp_of_nilpotent_ad m β
      rw [← h_arg_5757] at hf
      simp only [GermEmbedding.indexed_field_coefficient, smul_sub, sum_sub_distrib, smul_ite, smul_zero, p.injective.eq_iff]
      simp only [Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true, ← h_arg_1171]
      linear_combination -hf
    have h_mem_2380 : series_coordinate_condition 𝒪 (.inr (p i)) (z ^ m * (f - ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)))
        ((∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
          exists_eval_sub_eq_sum 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) -
          ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p i) m k f • PowerSeries.X ^ (m - 1 - k)) := by
      have e : z ^ m * (f - ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)) =
          z ^ m * f - ∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p i) m k f • z ^ (m - 1 - k) := by
        rw [mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [mul_smul_comm, inv_pow, ← pow_sub₀ _ (𝒪.homogeneous_reduction_ne_zero_1 _) (by omega : k + 1 ≤ m),
          show m - (k + 1) = m - 1 - k by omega]
      rw [e]
      exact (hS i m β).fg_adjoin_and_is_transcendence_basis (series_coordinate_condition_sum _ _ _ fun k _ => (power_series_coordinate.pow _).smul _)
    rw [← hgf] at h_mem_2380
    have key := congrArg (PowerSeries.coeff (j + m)) (((power_series_coordinate.pow m).mul hg).plane_interpolation_bound h_mem_2380)
    have h_loc_8439 : PowerSeries.coeff (j + m) (∑ k ∈ range m, marked_expansion_coefficient 𝒪 (p i) m k f •
        (PowerSeries.X : PowerSeries P.L) ^ (m - 1 - k)) = 0 := by
      rw [map_sum]
      exact sum_eq_zero fun k hk => by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, if_neg (by have := mem_range.mp hk; omega), smul_zero]
    rw [PowerSeries.coeff_X_pow_mul, map_sub, h_loc_8439, sub_zero, truncated_taylor_coeff_sum, map_add, PowerSeries.coeff_C] at key
    simp only [map_sum, PowerSeries.coeff_smul, exists_eval_sub_eq_sum, PowerSeries.coeff_mk, smul_eq_mul] at key
    rw [key]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [if_pos (by omega), show j + m - (m - a) = j + a by omega]

end Corollaries_1.Curves_1
