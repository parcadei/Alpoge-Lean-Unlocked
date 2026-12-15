import P.Full_M69904
import P.ValuationPowDegreeLeOfTotalDegreeLe_M73450
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter
noncomputable section

def trdeg_of_independent_coordinate_polynomials (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def exists_intermediate_field_with_indep_generators {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def eval_eq_zero_of_mapped_theta_vanishing (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def valuation_relation_condition {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def valuation_set_relation_1 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def sup_coordinate_valuation {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def operator_compatibility (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure BigradedVariableIdeal (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ eval_eq_zero_of_mapped_theta_vanishing k y → max 1 (sup_coordinate_valuation O fun i => aeval y (F (.inl i))) = max 1 (sup_coordinate_valuation O fun i => y (.inl i)) ^ d

namespace BigradedVariableIdeal
variable {k : Type} [Field k] (S : BigradedVariableIdeal k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def power_series_evaluation_condition (y : S.ι → Ω) : Prop := S.I ≤ eval_eq_zero_of_mapped_theta_vanishing k y
def GeneralPosition_1 (y : S.ι → Ω) : Prop := eval_eq_zero_of_mapped_theta_vanishing k y = S.I
def cont_diff_at_complex_linear_apply (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def exists_bounded_conjugate_fields (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def is_metric_interpolant (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def IndependentTriple (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def embedded_point_condition (D : Ideal S.R) : Prop := {D' | S.is_metric_interpolant D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def SublatticeShiftAndTailConditions : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.GeneralPosition_1 y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.exists_bounded_conjugate_fields y) * S.d ^ S.n < p
def mab_100 (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = S.cont_diff_at_complex_linear_apply^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPosition_1 y → valuation_relation_condition O y D → (S.mab_100 O l y).ncard = e
def SeparatedCriticalValues (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def valuation_sequence_condition (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.GeneralPosition_1 (y b)) ∧ ∀ b, S.cont_diff_at_complex_linear_apply (y (b + 1)) = y b
def ideal_family_orbit_relation (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.is_metric_interpolant D →
  valuation_relation_condition O (y b) D → valuation_relation_condition O (y' b) D' → S.IndependentTriple C D → S.IndependentTriple C D' →
    valuation_set_relation_1 O (S.exists_bounded_conjugate_fields (y' b)) (S.exists_bounded_conjugate_fields (y b)) ∧ valuation_set_relation_1 O (S.exists_bounded_conjugate_fields (y b)) (S.exists_bounded_conjugate_fields (y' b))
def GradedOperatorExpansion (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.is_metric_interpolant D →
  valuation_relation_condition O (y b) D → valuation_relation_condition O (y' b) D' → S.IndependentTriple C D → S.IndependentTriple C D' → valuation_set_relation_1 O (S.exists_bounded_conjugate_fields (y' b)) (S.exists_bounded_conjugate_fields (y b))
structure BlockNormalForm (y y' : ℤ → S.ι → Ω) : Prop where
  valuation_condition_at : S.valuation_sequence_condition y
  target_condition : S.valuation_sequence_condition y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.ideal_family_orbit_relation C y y'
def admissible_coordinates (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.power_series_evaluation_condition z' ∧ S.cont_diff_at_complex_linear_apply^[j] z' = z ∧ eval z' P ≠ 0
end BigradedVariableIdeal

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure DerivationEmbeddingInvariance (k : Type) [Field k] extends BigradedVariableIdeal k where
  pos : 0 < n
  hom : Hom I
  induced_element_map : ∀ i, (F i).IsHomogeneous d

namespace DerivationEmbeddingInvariance
variable {k : Type} [Field k] (S : DerivationEmbeddingInvariance k)
def point_set_condition (x : S.ι → k) : Prop := S.power_series_evaluation_condition x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.cont_diff_at_complex_linear_apply^[a + b * j] x) P ≠ 0
def binary_value_condition_1 : Prop := ∀ x, S.point_set_condition x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.cont_diff_at_complex_linear_apply^[n] x) P = 0}.Finite
end DerivationEmbeddingInvariance

structure Quot {k : Type} [Field k] (S : DerivationEmbeddingInvariance k) where
  T : DerivationEmbeddingInvariance k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) → D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) = D →
    eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply^[b] y) (T.cont_diff_at_complex_linear_apply q)) = D ∧ exists_intermediate_field_with_indep_generators q ⊆ adjoin k (exists_intermediate_field_with_indep_generators y ∪ exists_intermediate_field_with_indep_generators (T.cont_diff_at_complex_linear_apply q))
  exists_theta_mem_mul_with_smul_identity : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.power_series_evaluation_condition y →
    D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim (S.cont_diff_at_complex_linear_apply^[b] y) q) → ∃ q', D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q') ∧ T.cont_diff_at_complex_linear_apply q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim y q) → q ≠ 0 →
    trdeg_of_independent_coordinate_polynomials (adjoin k (exists_intermediate_field_with_indep_generators q)) (exists_intermediate_field_with_indep_generators y) ≤ m

end
end ValuedFieldExtensions_6
