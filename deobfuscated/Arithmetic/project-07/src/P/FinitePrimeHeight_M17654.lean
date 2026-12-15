module
public import P.DerivationJacobian_M51620
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField Height IsDedekindDomain Real Module AbcStatement_1 dedekind_domain_field_condition_2

namespace has_equivariant_lift

section indexed_field_extension_principle

variable {F : Type} [Field F] [NumberField F]

def integral_outside_places (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def prime_weight (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def local_congruence_set {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, integral_outside_places S (x i)) ∧ ∑ i, a i * x i = 1 ∧ field_tuple_condition_1 fun i => a i * x i}

open scoped Classical in
def tuple_exceptional_places {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def finite_prime_height_1 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def bounded_local_vectors {n : ℕ} (Adj_101 : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, integral_outside_places Adj_101 (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ tuple_height_1 t ∧ tuple_height_1 t ≤ κ * V}

end indexed_field_extension_principle

def bounded_vector_set {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def gaussian_integer_box (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def finset_additive_condition {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def additive_tuple_condition {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def gaussian_even_tuples (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussian_integer_box m).filter fun x => ∑ j, x j = 0 ∧ ¬ additive_tuple_condition x

def approximation_bound (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def gaussian_tuples_with_target (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussian_integer_box m).filter fun x => x 0 = z ∧ finset_additive_condition x .univ

open scoped Classical in
def gaussian_partition_tuples {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => gaussian_integer_box m).filter fun x => ∀ b ∈ P.parts, finset_additive_condition x b

def number_field_approximation_condition_1 (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (local_congruence_set S a).Finite ∧ ((local_congruence_set S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end has_equivariant_lift

open has_equivariant_lift

def exists_number_field_approximation_constant : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, number_field_approximation_condition_1 F n η C

def local_approximation_property : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((gaussian_even_tuples l m).card : ℝ) ≤ C * ((gaussian_integer_box m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def arithmetic_ideal_condition_4 : Prop := parameter_fiber_height_condition → exists_number_field_approximation_constant

def arithmetic_ideal_bound : Prop := parameter_fiber_height_condition → local_approximation_property

namespace has_equivariant_lift

def bounded_local_vectors_of_prime_weight : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (Adj_101 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → prime_weight Adj_101 ≤ κ * V →
      bounded_vector_set (bounded_local_vectors (n := n) Adj_101 V κ) B

def arithmetic_prime_condition_7 : Prop := parameter_fiber_height_condition → bounded_local_vectors_of_prime_weight

def gaussian_tuple_condition : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (scaled_pair_sum : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, scaled_pair_sum x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def gaussian_partition_condition : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def gaussian_sum_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    coordinate_height_1 t ≤ 2 * n * tuple_height_1 t

def gaussian_counting_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, integral_outside_places S (x i)) →
      coordinate_height_1 (fun i => a i * x i) =
        finite_prime_height_1 S a + prime_weight (tuple_exceptional_places S fun i => a i * x i)

def gaussian_block_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | tuple_height_1 t ≤ H}.Finite

def simultaneous_approximation_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      prime_weight U ≤ (2 + 1 / β) * V →
      bounded_vector_set {x | x ∈ local_congruence_set S a ∧
        V ≤ prime_weight (tuple_exceptional_places S fun i => a i * x i) ∧
        tuple_exceptional_places S (fun i => a i * x i) ⊆ U} B

def arithmetic_prime_bound : Prop :=
  jacobian_dedekind_height_condition → bounded_local_vectors_of_prime_weight → gaussian_sum_condition → gaussian_counting_bound → gaussian_block_condition → simultaneous_approximation_bound

def gaussian_tuple_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, number_field_approximation_condition_1 F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ local_congruence_set S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ local_congruence_set S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def arithmetic_residue_condition : Prop :=
  simultaneous_approximation_bound → gaussian_tuple_condition → gaussian_partition_condition → gaussian_tuple_bound → exists_number_field_approximation_constant

def gaussian_partition_bound : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, finset_additive_condition x b

def gaussian_sum_bound : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def gaussian_even_moment_condition : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ finset_additive_condition x b

def gaussian_block_bound : Prop :=
  ∀ m : ℕ, 0 < m → (gaussian_integer_box m).Nonempty → 2 ^ approximation_bound m ≤ (gaussian_integer_box m).card

def gaussian_uniform_estimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * approximation_bound m ∧
      ∀ z ∈ gaussian_integer_box m, ∀ w ∈ gaussian_integer_box m, integral_outside_places S (φ z / φ w)

def finite_place_constraint : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((gaussian_tuples_with_target k m z).card : ℝ) ≤ C * ((gaussian_integer_box m).card : ℝ) ^ e

def arithmetic_residue_bound : Prop := exists_number_field_approximation_constant → gaussian_block_bound → gaussian_uniform_estimate → finite_place_constraint

def global_approximation_condition : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((gaussian_partition_tuples P m).card : ℝ) ≤ C * ((gaussian_integer_box m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def arithmetic_local_condition_1 : Prop := finite_place_constraint → global_approximation_condition

def arithmetic_global_condition : Prop :=
  gaussian_partition_bound → gaussian_sum_bound → gaussian_even_moment_condition → global_approximation_condition →
    local_approximation_property

end has_equivariant_lift

end Corollaries_1
