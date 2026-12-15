module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Finset

namespace intermediate_field_polynomial_condition_2

def rational_derivation_of_leibniz {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (log_height_add_le_of_finrank_le : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := log_height_add_le_of_finrank_le
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f log_height_add_le_of_finrank_le) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def map_of_intertwining {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma coeff_map_intertwining {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (map_of_intertwining f q).coeff β = f (q.coeff β) := by
  classical
  rw [map_of_intertwining, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma map_coeff_monomial_1 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    map_of_intertwining f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [coeff_map_intertwining f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma intertwining_map_comp {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : map_of_intertwining g (map_of_intertwining f q) = map_of_intertwining (g ∘ f) q := by
  ext β
  rw [coeff_map_intertwining g h', coeff_map_intertwining f h, coeff_map_intertwining (g ∘ f) (by simp [h, h'])]
  rfl

lemma polynomial_differential_eq_sum {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    polynomial_differential_1 D q = ∑ i, MvPolynomial.X i * map_of_intertwining (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = polynomial_differential_1 (fun i => D i) q)
include hδ

lemma derivation_constant (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, polynomial_differential_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', map_coeff_monomial_1 _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma derivation_variable_eq_zero (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, polynomial_differential_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : map_of_intertwining (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      map_coeff_monomial_1 _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def polynomial_matrix_map_2 (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma matrix_entry_eq_map_coeff (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    polynomial_matrix_map_2 φ q a b = map_of_intertwining (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [map_coeff_monomial_1 _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [polynomial_matrix_map_2, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [coeff_map_intertwining (fun o : O => φ o a b) hz]

lemma matrix_polynomial_variable_mul (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    polynomial_matrix_map_2 φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * polynomial_matrix_map_2 φ q a b := by
  have hX : polynomial_matrix_map_2 φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [polynomial_matrix_map_2, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma matrix_representation_entry (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    polynomial_matrix_map_2 (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [matrix_entry_eq_map_coeff, ← MvPolynomial.monomial_zero', map_coeff_monomial_1 _ (by simp), MvPolynomial.monomial_zero']

lemma det_sub_mem_ideal {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section SmoothHomogeneousPresentation
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι M : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P) {e : ℕ} (Φ : DifferentialMatrixModel Y e) (p : M → ι)

def rational_coordinate_derivation (i : M) : Derivation ℚ P.L P.L :=
  rational_derivation_of_leibniz (fun c => ∑ j, derivation_embedding_entry P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma derivation_entry_eq_sum (i : M) (c : P.L) : rational_coordinate_derivation p i c = ∑ j, derivation_embedding_entry P (p i) j • P.pd (.inl j) c := rfl

def coordinate_derivation_1 (i : M) : Derivation ℚ Y.E Y.E :=
  rational_derivation_of_leibniz (fun g => ∑ j, derivation_embedding_entry P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma embedded_derivation_eq_sum (i : M) (g : Y.E) : coordinate_derivation_1 Y p i g = ∑ j, derivation_embedding_entry P (p i) j • Y.pd (.inl j) g := rfl

lemma embedded_derivation_mem (i : M) (g : Y.E) (hg : g ∈ Φ.O) : coordinate_derivation_1 Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.der_100 _ g hg) _

def coordinate_derivation_on_subring (i : M) : Derivation ℚ Φ.O Φ.O :=
  rational_derivation_of_leibniz (fun g => ⟨coordinate_derivation_1 Y p i g, embedded_derivation_mem Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (coordinate_derivation_1 Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma coe_restricted_derivation_1 (i : M) (g : Φ.O) : (coordinate_derivation_on_subring Y Φ p i g : Y.E) = coordinate_derivation_1 Y p i g := rfl

def monomial_derivation (a : 𝓑.sta_100) : Derivation ℚ P.L P.L :=
  rational_derivation_of_leibniz (exists_integral_curve_on_compact P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma matrix_restricted_derivation_apply (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (coordinate_derivation_on_subring Y Φ p i g) a b = rational_coordinate_derivation p i (Φ.mat g a b) := by
  have h : coordinate_derivation_on_subring Y Φ p i g = ∑ j, derivation_embedding_entry P (p i) j • (⟨_, Φ.der_100 (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [coe_restricted_derivation_1, embedded_derivation_eq_sum]
  rw [h, map_sum, derivation_entry_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.matrix_entry_eq, Matrix.map_apply, smul_eq_mul]

end SmoothHomogeneousPresentation

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P) {e : ℕ} (Φ : DifferentialMatrixModel Y e)

lemma integer_sub_coordinate_ne_zero (q : 𝓑.sta_100 ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma partial_right_embedding_eq_zero (j : 𝓑.sta_100) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.partial_coordinate]
  simp

lemma local_derivation_resolvent (j : 𝓑.sta_100) :
    P.pd (.inl j) (exists_local_derivation P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * exists_local_derivation P e) := by
  have hN : exists_local_derivation P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have h_mem_588 : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.partial_coordinate]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.partial_coordinate]
    simp [𝓑.derivation_eq]
  rw [hN, Derivation.leibniz, h_mem_588, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (integer_sub_coordinate_ne_zero (e := e) (.inl j)), one_mul, mul_neg_one]

lemma derivative_eq_inverse_matrix_sum (a : 𝓑.sta_100) (c : P.L) :
    exists_integral_curve_on_compact P a c = ∑ j, (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [exists_integral_curve_on_compact]

lemma inverse_reduction_entry (a : 𝓑.sta_100) (j : 𝓑.sta_100) :
    exists_integral_curve_on_compact P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ a j := by
  rw [derivative_eq_inverse_matrix_sum]
  simp [P.partial_coordinate, 𝓑.derivation_eq]

lemma homogeneous_coordinate_mem (q : ι) (n : ℕ) : Y.coordinate_pow_mem_of_homogeneous_system q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, derivation_embedding_entry P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.adjoin_mem _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.adjoin_mem _) _)
  have exists_strip_exp_power : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, derivation_embedding_entry P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.der_100 _ _ ih
  rw [GermEmbedding.coordinate_pow_mem_of_homogeneous_system, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (exists_strip_exp_power n)

lemma embedding_entry_mul_resolvent (q : ι) : (Φ.mat ⟨Y.coordinate_pow_mem_of_homogeneous_system q 0, homogeneous_coordinate_mem Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, derivation_embedding_entry P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.coordinate_pow_mem_of_homogeneous_system q 0, homogeneous_coordinate_mem Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.adjoin_mem (.inr q)⟩ - ∑ j, derivation_embedding_entry P q j • (⟨_, Φ.adjoin_mem (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [GermEmbedding.coordinate_pow_mem_of_homogeneous_system]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.matrix_eq_1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.matrix_eq_1, smul_eq_mul]

end Points

section indexed_field_extension_principle
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι M : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (p : M → ι)

lemma derivation_right_coordinate_eq_zero (i : M) (q : ι) (f : K) : rational_coordinate_derivation p i (P.x (.inr q) f) = 0 := by
  simp [derivation_entry_eq_sum, partial_right_embedding_eq_zero]

lemma derivation_right_resolvent_eq_zero (i : M) (e : ℕ) (q : ι) : rational_coordinate_derivation p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [derivation_entry_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, partial_right_embedding_eq_zero]
  simp

lemma integral_curve_reduction_product (i : M) (c : P.L) : rational_coordinate_derivation p i c = ∑ a, exi_110 P (.inr (p i)) a * exists_integral_curve_on_compact P a c := by
  simp only [derivation_entry_eq_sum, derivation_embedding_entry, inverse_reduction_entry]
  simp only [derivative_eq_inverse_matrix_sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end indexed_field_extension_principle

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P) {e : ℕ} (Φ : DifferentialMatrixModel Y e) (p : M → ι)

lemma polynomial_derivation_base_change (h_loc_20475 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_loc_4882 : ∀ q, h_loc_20475 q = polynomial_differential_1 (fun i => ⇑(rational_coordinate_derivation p i)) q)
    (h_loc_9929 : Derivation ℚ (MvPolynomial 𝓑.sta_100 P.L) (MvPolynomial 𝓑.sta_100 P.L))
    (h_loc_19958 : ∀ q, h_loc_9929 q = polynomial_differential_1 (fun a => ⇑(monomial_derivation (P := P) a)) q) (q : MvPolynomial 𝓑.sta_100 P.L) :
    map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) (standard_monomial_polynomial P q) = h_loc_20475 (map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) q) := by
  have hF : ∀ q, standard_monomial_polynomial P q = h_loc_9929 q := fun q => (h_loc_19958 q).symm
  have h_loc_22134 : ∀ a, h_loc_20475 (map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [map_of_equiv_add_smul, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, derivation_variable_eq_zero _ h_loc_20475 h_loc_4882, derivation_constant _ h_loc_20475 h_loc_4882]
    simp [exi_110, derivation_right_coordinate_eq_zero]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, derivation_constant _ h_loc_9929 h_loc_19958, map_of_equiv_add_smul, map_of_equiv_add_smul, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      derivation_constant _ h_loc_20475 h_loc_4882]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, integral_curve_reduction_product,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, monomial_derivation (P := P) b c = exists_integral_curve_on_compact P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [map_of_equiv_add_smul, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, derivation_variable_eq_zero _ h_loc_9929 h_loc_19958, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := h_loc_22134 a
    simp only [map_of_equiv_add_smul, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma polynomial_derivation_restrict (h_arg_6176 : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (h_mem_1405 : ∀ q, h_arg_6176 q = polynomial_differential_1 (fun i => ⇑(coordinate_derivation_on_subring Y Φ p i)) q)
    (h_loc_20475 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_loc_4882 : ∀ q, h_loc_20475 q = polynomial_differential_1 (fun i => ⇑(rational_coordinate_derivation p i)) q) (g : MvPolynomial M Φ.O) :
    polynomial_matrix_map_2 Φ.mat.toRingHom (h_arg_6176 g) = (polynomial_matrix_map_2 Φ.mat.toRingHom g).map h_loc_20475 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, h_mem_1405, h_loc_4882, polynomial_differential_eq_sum, polynomial_differential_eq_sum, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix_polynomial_variable_mul, matrix_entry_eq_map_coeff, matrix_entry_eq_map_coeff, intertwining_map_comp (⇑(coordinate_derivation_on_subring Y Φ p i)) (map_zero _) _ (by simp),
    intertwining_map_comp _ (by simp) (⇑(rational_coordinate_derivation p i)) (map_zero _)]
  congr 2
  funext o
  exact matrix_restricted_derivation_apply Y Φ p i o a b

lemma resolvent_polynomial_expansion :
    (polynomial_matrix_map_2 Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.coordinate_pow_mem_of_homogeneous_system (p i) 0, homogeneous_coordinate_mem Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, derivation_embedding_entry P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (polynomial_matrix_map_2 Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.coordinate_pow_mem_of_homogeneous_system (p i) 0, homogeneous_coordinate_mem Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.coordinate_pow_mem_of_homogeneous_system (p i) 0, homogeneous_coordinate_mem Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, matrix_polynomial_variable_mul, matrix_representation_entry, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, embedding_entry_mul_resolvent, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P) {e : ℕ} (Φ : DifferentialMatrixModel Y e) (p : M → ι)

lemma power_series_coeff_compatibility (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : Y.weighted_moment_condition p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => polynomial_matrix_map_2 Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [matrix_entry_eq_map_coeff, coeff_map_intertwining _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.coordinate_pow_mem_of_homogeneous_system (p l) j, homogeneous_coordinate_mem Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, parabolic_lie_automorphism_exp_of_nilpotent_ad.2]
    simp
  have h_loc_21243 : ∀ l j, Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system (p l) j) = Φ.mat ⟨_, homogeneous_coordinate_mem Y Φ (p l) j⟩ := fun l j => by
    unfold DifferentialMatrixModel.exists_local_integral_matrix
    simp [homogeneous_coordinate_mem Y Φ (p l) j]
  have h_loc_19548 : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (parabolic_lie_automorphism_exp_of_nilpotent_ad.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, h_loc_21243, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, h_loc_19548]
  · simp [hab, hsum, h_loc_19548]

end Trunc

end intermediate_field_polynomial_condition_2

open intermediate_field_polynomial_condition_2 in
theorem intermediate_field_polynomial_condition_holds_2 : intermediate_field_polynomial_condition_2 := by
  intro hlo_166 hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ parabolic_lie_automorphism_exp_of_nilpotent_ad n
  obtain ⟨h_arg_6176, h_mem_1405⟩ := (hps Φ.O M (coordinate_derivation_on_subring Y Φ p)).1
  obtain ⟨h_loc_20475, h_loc_4882⟩ := (hps P.L M (rational_coordinate_derivation p)).1
  obtain ⟨h_loc_9929, h_loc_19958⟩ := (hps P.L 𝓑.sta_100 (monomial_derivation (P := P))).1
  set reindex_cast_complex : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.coordinate_pow_mem_of_homogeneous_system (p i) 0, homogeneous_coordinate_mem Y Φ (p i) 0⟩ : Φ.O) with h_mem_1140
  have hB : ∀ m β, ((PowerSeries.coeff m (semilinear_degree_transfer h_arg_6176 reindex_cast_complex)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.indexed_polynomial_series p)).coeff β := by
    intro m β
    have h1 : semilinear_degree_transfer (⇑h_arg_6176) reindex_cast_complex = semilinear_degree_transfer (polynomial_differential_1 fun i => ⇑(coordinate_derivation_on_subring Y Φ p i)) reindex_cast_complex := by
      congr 1
      funext q
      exact h_mem_1405 q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom reindex_cast_complex =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0) := by
      simp [h_mem_1140]
    have h3 := (hps Φ.O M (coordinate_derivation_on_subring Y Φ p)).2 Y.E (coordinate_derivation_1 Y p) Φ.O.val.toRingHom (fun _ _ => rfl) reindex_cast_complex m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, dif_105⟩ := hlo_166 (MvPolynomial M Φ.O) h_arg_6176
  have hA := dif_105 (MvPolynomial M P.L) (Fin (𝓑.m + 1)) h_loc_20475 (polynomial_matrix_map_2 Φ.mat.toRingHom)
    (polynomial_derivation_restrict Y Φ p h_arg_6176 h_mem_1405 h_loc_20475 h_loc_4882) reindex_cast_complex
  obtain ⟨h_loc_4255, h_loc_6165, h_arg_5992, -⟩ := hlo_166 (MvPolynomial M P.L) h_loc_20475
  rw [resolvent_polynomial_expansion, h_loc_4255, h_loc_6165] at hA
  · have wed_100 : h_loc_20475 (MvPolynomial.C (exists_local_derivation P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, derivation_embedding_entry P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (exists_local_derivation P e) := by
      rw [derivation_constant _ h_loc_20475 h_loc_4882, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derivation_entry_eq_sum, mul_assoc, ← map_mul]
      congr 2
      simp only [local_derivation_resolvent, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have eval2_smul_of_is_homogeneous : ∀ (c : P.L) (q : MvPolynomial 𝓑.sta_100 P.L),
        map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) (c • q) = c • map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) (MvPolynomial.C (exists_local_derivation P e)) = MvPolynomial.C (exists_local_derivation P e) :=
      MvPolynomial.aeval_C _ _
    have exists_strip_exp_power : ∀ r q, map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) ((standard_monomial_polynomial P)^[r] q) =
        (⇑h_loc_20475)^[r] (map_of_equiv_add_smul (fun i => exi_110 P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', polynomial_derivation_base_change p h_loc_20475 h_loc_4882 h_loc_9929 h_loc_19958, ih]
    have hT : PowerSeries.C (MvPolynomial.C (exists_local_derivation P e)) * semilinear_degree_transfer h_loc_20475 (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, derivation_embedding_entry P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        deformation_series P p (exists_local_derivation P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, h_arg_5992 _ _ m wed_100, deformation_series, PowerSeries.coeff_mk, transform_polynomial_atlas, eval2_smul_of_is_homogeneous, exists_strip_exp_power, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine det_sub_mem_ideal _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact power_series_coeff_compatibility Y Φ p κ γ parabolic_lie_automorphism_exp_of_nilpotent_ad _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, derivation_variable_eq_zero _ h_loc_20475 h_loc_4882, derivation_constant _ h_loc_20475 h_loc_4882]
    simp [derivation_right_resolvent_eq_zero]

end Corollaries_1.Curves_1
