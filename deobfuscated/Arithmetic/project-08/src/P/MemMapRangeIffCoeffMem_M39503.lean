module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open MvPolynomial Finset

namespace valuation_normalization_3

section DifferentialCoordinateSystem

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def derive_coefficients_1 (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem coeff_derive_coefficients_1 (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (derive_coefficients_1 d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [derive_coefficients_1, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem derive_coefficients_add (d : Derivation k L L) (p q : MvPolynomial σ L) :
    derive_coefficients_1 d (p + q) = derive_coefficients_1 d p + derive_coefficients_1 d q := by
  ext γ; simp [coeff_derive_coefficients_1]

theorem derive_coefficients_smul (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    derive_coefficients_1 d (c • p) = c • derive_coefficients_1 d p := by
  ext γ; simp [coeff_derive_coefficients_1]

theorem derive_coefficients_const (d : Derivation k L L) (c : L) :
    derive_coefficients_1 d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [coeff_derive_coefficients_1, coeff_C]; split_ifs <;> simp

theorem derive_coefficients_const_mul (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    derive_coefficients_1 d (C c * p) = C (d c) * p + C c * derive_coefficients_1 d p := by
  ext γ; simp [coeff_derive_coefficients_1, coeff_C_mul, Derivation.leibniz]; ring

theorem derive_coefficients_var_mul (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    derive_coefficients_1 d (X i * p) = X i * derive_coefficients_1 d p := by
  classical
  ext γ; simp only [coeff_derive_coefficients_1, coeff_X_mul']; split_ifs <;> simp

theorem derive_coefficients_mul (d : Derivation k L L) (p q : MvPolynomial σ L) :
    derive_coefficients_1 d (p * q) = p * derive_coefficients_1 d q + q * derive_coefficients_1 d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [derive_coefficients_const_mul, derive_coefficients_const]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, derive_coefficients_add, derive_coefficients_add, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, derive_coefficients_var_mul, h, mul_comm p (X i), derive_coefficients_var_mul]
    ring

theorem derive_coefficients_one (d : Derivation k L L) : derive_coefficients_1 d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, derive_coefficients_const, Derivation.map_one_eq_zero, C_0]

theorem iterate_derivation_sum_1 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_derivation_mul (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.1 • (δ^[weighted_polynomial_degree.1] p * δ^[weighted_polynomial_degree.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def iterate_derivation (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem inverse_factorial_product [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem divided_iterate_mul [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    iterate_derivation δ n (p * q) = ∑ weighted_polynomial_degree ∈ antidiagonal n, iterate_derivation δ weighted_polynomial_degree.1 p * iterate_derivation δ weighted_polynomial_degree.2 q := by
  rw [iterate_derivation, iterate_derivation_mul, Finset.smul_sum]
  refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
  rw [iterate_derivation, iterate_derivation, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    inverse_factorial_product (mem_antidiagonal.1 hij)]

theorem divided_iterate_one (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    iterate_derivation δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [iterate_derivation]
  | succ n =>
    rw [iterate_derivation, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def coefficient_series_hom [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => iterate_derivation δ m (C f)
  map_one' := by ext m; simp [divided_iterate_one, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, divided_iterate_mul]
  map_zero' := by ext m; simp [iterate_derivation]
  map_add' f g := by ext m; simp [iterate_derivation, iterate_map_add]

theorem coeff_derivation_series [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (coefficient_series_hom δ f) = iterate_derivation δ m (C f) :=
  PowerSeries.coeff_mk m fun m => iterate_derivation δ m (C f)

theorem homogeneous_derive_coefficients (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (derive_coefficients_1 d p).IsHomogeneous n := by
  intro γ hγ
  rw [coeff_derive_coefficients_1] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem sum_perm_add_index_succ (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem homogeneous_sequence_truncation {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (sequence_truncation_value c D).IsHomogeneous (D ^ 2) := by
  rw [sequence_truncation_value, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← sum_perm_add_index_succ D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem mem_map_range_iff_coeff_mem (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem sequence_truncation_mem_range {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    sequence_truncation_value c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [sequence_truncation_value, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def polynomial_derivation_1 (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * derive_coefficients_1 (d a) p
  map_add' p q := by simp only [derive_coefficients_add, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [derive_coefficients_smul, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [derive_coefficients_one]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, derive_coefficients_mul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem polynomial_derivation_eq_sum (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    polynomial_derivation_1 d p = ∑ a, X a * derive_coefficients_1 (d a) p := rfl

theorem polynomial_derivation_const (d : σ → Derivation k L L) (c : L) :
    polynomial_derivation_1 d (C c) = ∑ a, X a * C (d a c) := by
  simp only [polynomial_derivation_eq_sum, derive_coefficients_const]

theorem polynomial_derivation_var (d : σ → Derivation k L L) (i : σ) : polynomial_derivation_1 d (X i) = 0 := by
  rw [polynomial_derivation_eq_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, derive_coefficients_var_mul, derive_coefficients_one, mul_zero,
    mul_zero]

theorem iterate_derivation_var_mul (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (polynomial_derivation_1 d)^[n] (X i * p) = X i * (polynomial_derivation_1 d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      polynomial_derivation_var, smul_zero, add_zero, smul_eq_mul]


theorem derivative_derivation_series [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (coefficient_series_hom (polynomial_derivation_1 d) f) =
      ∑ a, PowerSeries.C (X a) * coefficient_series_hom (polynomial_derivation_1 d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, coefficient_series_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [iterate_derivation, Function.iterate_succ_apply, polynomial_derivation_const, iterate_derivation_sum_1]
  simp only [iterate_derivation_var_mul, iterate_derivation, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem homogeneous_polynomial_derivation (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (polynomial_derivation_1 d p).IsHomogeneous (n + 1) := by
  rw [polynomial_derivation_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (homogeneous_derive_coefficients _ hp)

theorem homogeneous_divided_iterate_const (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (iterate_derivation (polynomial_derivation_1 d) n (C f)).IsHomogeneous n := by
  have h : ((polynomial_derivation_1 d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact homogeneous_polynomial_derivation d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem divided_iterate_const_mem_range (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    iterate_derivation (polynomial_derivation_1 d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (polynomial_derivation_1 d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', polynomial_derivation_eq_sum]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [mem_map_range_iff_coeff_mem]
      intro γ
      rw [coeff_derive_coefficients_1]
      exact hd a _ ((mem_map_range_iff_coeff_mem F _).1 ih γ)
  rw [iterate_derivation, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end DifferentialCoordinateSystem


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι))

theorem variable_mem_singleton_adjoin (j : 𝓑.sta_100) (f : K) : P.x (.inl j) f ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem derivation_mem_adjoin_2 (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) : d y ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem partial_mem_adjoin (i : 𝓑.sta_100 ⊕ ι) {y : P.L} (hy : y ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) :
    P.pd i y ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) := by
  refine derivation_mem_adjoin_2 P _ (fun j f => ?_) hy
  rw [P.partial_coordinate]
  split_ifs with h
  · subst h; exact variable_mem_singleton_adjoin P j _
  · exact zero_mem _

theorem inl_coordinate_mem_adjoin (a j : 𝓑.sta_100) :
    (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) := by
  let M : Matrix 𝓑.sta_100 𝓑.sta_100 (P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨exi_110 P (.inl j) b, variable_mem_singleton_adjoin P j _⟩
  have hM : (Matrix.of fun j b => exi_110 P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem curve_term_mem_adjoin (a : 𝓑.sta_100) {y : P.L} (hy : y ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl)) :
    exists_integral_curve_on_compact P a y ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) := by
  simp only [exists_integral_curve_on_compact, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (inl_coordinate_mem_adjoin P a j) (partial_mem_adjoin P _ hy)

theorem local_derivation_mem_generated_field (e : ℕ) : exists_local_derivation P e ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (variable_mem_singleton_adjoin P j _)

end Flow

end valuation_normalization_3

open valuation_normalization_3 in
theorem valuation_normalization_5 : valuation_normalization_3 := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨coefficient_series_hom (polynomial_derivation_1 (exists_integral_curve_on_compact P)), fun f m => coeff_derivation_series _ f m,
    fun f => derivative_derivation_series (exists_integral_curve_on_compact P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact homogeneous_sequence_truncation (fun m => homogeneous_divided_iterate_const (exists_integral_curve_on_compact P) _ m) D
  · have hf : exists_local_derivation P e / exists_local_derivation P 0 ∈ P.fg_adjoin_and_is_transcendence_basis (Set.range Sum.inl) := div_mem (local_derivation_mem_generated_field P e) (local_derivation_mem_generated_field P 0)
    exact (mem_map_range_iff_coeff_mem _ _).1
      (sequence_truncation_mem_range _ (fun m => divided_iterate_const_mem_range _ (exists_integral_curve_on_compact P) (fun a _ hy => curve_term_mem_adjoin P a hy) hf m) D) β

end Corollaries_1.Curves_1
