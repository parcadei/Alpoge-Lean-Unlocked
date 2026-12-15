module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Module IntermediateField Finset Polynomial

namespace ideal_norm_condition_7

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

theorem aeval_injective_of_transcendental_2 : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem linear_independent_adjoin_gen_powers (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr aeval_injective_of_transcendental_2)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem linear_independent_pow_mul_basis (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (linear_independent_adjoin_gen_powers (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def exists_geometric_bound_of_generators : Y.E := Y.y 𝓑.t

theorem integral_relation_of_relatively_closed (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (exists_geometric_bound_of_generators Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have wed_100 : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((linear_independent_pow_mul_basis N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • exists_geometric_bound_of_generators Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, exists_geometric_bound_of_generators]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp wed_100 _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def gen_100 (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (exists_geometric_bound_of_generators Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem gen_100.add {f g : Y.E} (hf : gen_100 Y f) (hg : gen_100 Y g) :
    gen_100 Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem gen_100.generating_point_mul_aeval {f : Y.E} (hf : gen_100 Y f) (h : P.L[X]) :
    gen_100 Y (aeval (exists_geometric_bound_of_generators Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem gen_100.pol_100 {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, gen_100 Y (f i)) :
    gen_100 Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => gen_100.add) ⟨0, by simp⟩ hf

theorem map_omega_zero : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.pow_zero_eq]
  simp

theorem aeval_generating_point_condition (h : P.L[X]) : gen_100 Y (aeval (exists_geometric_bound_of_generators Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (exists_geometric_bound_of_generators Y)), ite_mul, map_omega_zero]⟩

theorem generating_point_of_basis (l : Fin (𝓑.m + 1)) : gen_100 Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem map_aeval_parameter (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (exists_geometric_bound_of_generators Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem map_omega_mul (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (exists_geometric_bound_of_generators Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [map_aeval_parameter]

theorem gen_100.mul {f g : Y.E} (hf : gen_100 Y f) (hg : gen_100 Y g) :
    gen_100 Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine gen_100.pol_100 _ fun l _ => gen_100.pol_100 _ fun l' _ => ?_
  have : aeval (exists_geometric_bound_of_generators Y) (a l) * Y.y (𝓑.ω l) * (aeval (exists_geometric_bound_of_generators Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (exists_geometric_bound_of_generators Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, map_omega_mul]
  exact (gen_100.pol_100 _ fun a _ => (generating_point_of_basis a).generating_point_mul_aeval _).generating_point_mul_aeval _

theorem standard_monomial_eval (j : 𝓑.sta_100 ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (exists_geometric_bound_of_generators Y) h) = aeval (exists_geometric_bound_of_generators Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (exists_geometric_bound_of_generators Y) = 0 := Y.partial_y_eq_zero j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.pd_algebra_map, mul_comm]

theorem gen_100.deriv_eval_eq_sum_linear_coeff_mul_deriv {f : Y.E} (hf : gen_100 Y f) (j : 𝓑.sta_100 ⊕ ι) : gen_100 Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine gen_100.pol_100 _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := standard_monomial_eval (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.partial_y_eq_zero, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (generating_point_of_basis l).generating_point_mul_aeval _

variable (Y) in
def exists_lift_of_reduction (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ gen_100 Y (aeval (exists_geometric_bound_of_generators Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.generating_point_mul_aeval h').add (hg.generating_point_mul_aeval h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using aeval_generating_point_condition (Y := Y) (C c)⟩

theorem gen_100.fg_adjoin_and_is_transcendence_basis {f g : Y.E} (hf : gen_100 Y f) (hg : gen_100 Y g) :
    gen_100 Y (f - g) := by
  have := hf.add (hg.generating_point_mul_aeval (-1))
  simpa [sub_eq_add_neg] using this

theorem generating_point_mem_lift {e : ℕ} {f : Y.E} (hf : gen_100 Y f) : f ∈ exists_lift_of_reduction Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem partial_derivative_mem_lift {e : ℕ} (j : 𝓑.sta_100 ⊕ ι) {f : Y.E} (hf : f ∈ exists_lift_of_reduction Y e) : Y.pd j f ∈ exists_lift_of_reduction Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := standard_monomial_eval (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.deriv_eval_eq_sum_linear_coeff_mul_deriv j).generating_point_mul_aeval h).fg_adjoin_and_is_transcendence_basis (hb.generating_point_mul_aeval h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def reduction_lift (e : ℕ) : exists_lift_of_reduction Y e := ⟨exists_geometric_bound_of_generators Y, generating_point_mem_lift (by simpa using aeval_generating_point_condition (Y := Y) X)⟩

variable (Y) in
def graded_generator_1 (e : ℕ) (l : Fin (𝓑.m + 1)) : exists_lift_of_reduction Y e := ⟨Y.y (𝓑.ω l), generating_point_mem_lift (generating_point_of_basis l)⟩

theorem coe_aeval_intermediate_field {e : ℕ} (q : P.L[X]) : ((aeval (reduction_lift Y e) q : exists_lift_of_reduction Y e) : Y.E) = aeval (exists_geometric_bound_of_generators Y) q :=
  (aeval_algHom_apply (exists_lift_of_reduction Y e).val (reduction_lift Y e) q).symm.trans rfl

variable (Y) in
def specialized_polynomial_system (e : ℕ) : Ideal (exists_lift_of_reduction Y e) := Ideal.span {reduction_lift Y e - (e : exists_lift_of_reduction Y e)}

variable (Y) in
abbrev extension_data (e : ℕ) : Type := exists_lift_of_reduction Y e ⧸ specialized_polynomial_system Y e

variable (Y) in
def reduce (e : ℕ) : exists_lift_of_reduction Y e →ₐ[P.L] extension_data Y e := Ideal.Quotient.mkₐ P.L (specialized_polynomial_system Y e)

theorem reduce_parameter (e : ℕ) : reduce Y e (reduction_lift Y e) = (e : extension_data Y e) := by
  have h : reduce Y e (reduction_lift Y e - (e : exists_lift_of_reduction Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem adjoin_aeval_eq_eval (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (reduction_lift Y e) q) = algebraMap P.L (extension_data Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, reduce_parameter, ← map_natCast (algebraMap P.L (extension_data Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def lifted_coordinate (e : ℕ) (l : Fin (𝓑.m + 1)) : extension_data Y e := reduce Y e (graded_generator_1 Y e l)

theorem reduce_eq_sum_eval_smul (e : ℕ) (x : exists_lift_of_reduction Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (exists_geometric_bound_of_generators Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • lifted_coordinate Y e l := by
  have : x = ∑ l, aeval (reduction_lift Y e) (a l) * graded_generator_1 Y e l := by
    apply Subtype.ext
    simp [hx, coe_aeval_intermediate_field, graded_generator_1]
  rw [this, map_sum]
  simp [adjoin_aeval_eq_eval, lifted_coordinate, Algebra.smul_def]

theorem top_le_span_reduced_family (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (lifted_coordinate Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := reduce_eq_sum_eval_smul e (aeval (reduction_lift Y e) h * x) a (by simpa [coe_aeval_intermediate_field] using ha)
  rw [map_mul, adjoin_aeval_eq_eval, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem linear_independent_reduced_family (e : ℕ) : LinearIndependent P.L (lifted_coordinate Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • graded_generator_1 Y e l) ∈ specialized_polynomial_system Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, lifted_coordinate] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (exists_geometric_bound_of_generators Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [reduction_lift, graded_generator_1] using congrArg Subtype.val ho
  have hz := integral_relation_of_relatively_closed Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (exists_geometric_bound_of_generators Y) h * ((o : Y.E) * (exists_geometric_bound_of_generators Y - e)) -
          (exists_geometric_bound_of_generators Y - e) * (aeval (exists_geometric_bound_of_generators Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def adjoin_basis (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (extension_data Y e) :=
  Basis.mk (linear_independent_reduced_family e) (top_le_span_reduced_family e)

variable (Y) in
def reduction_matrix_representation (e : ℕ) : exists_lift_of_reduction Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (adjoin_basis Y e)).comp (reduce Y e)

theorem adjoin_basis_apply (e : ℕ) (l : Fin (𝓑.m + 1)) : adjoin_basis Y e l = lifted_coordinate Y e l :=
  Basis.mk_apply _ _ _

theorem adjoin_basis_repr_sum (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (adjoin_basis Y e).repr (∑ i, c i • lifted_coordinate Y e i) a = c a := by
  simp_rw [← adjoin_basis_apply]
  rw [Basis.repr_sum_self]

theorem multiplication_matrix_entry (e : ℕ) (f : exists_lift_of_reduction Y e) (a b : Fin (𝓑.m + 1)) :
    reduction_matrix_representation Y e f a b = (adjoin_basis Y e).repr (reduce Y e (f * graded_generator_1 Y e b)) a := by
  simp [reduction_matrix_representation, Algebra.leftMulMatrix_eq_repr_mul, adjoin_basis_apply, lifted_coordinate]

theorem partial_smul_basis (j : 𝓑.sta_100 ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.partial_y_eq_zero, Y.pd_algebra_map]
  simp [Algebra.smul_def, mul_comm]

theorem partial_eq_sum_partial_coeff (e : ℕ) (j : 𝓑.sta_100 ⊕ ι) (x : exists_lift_of_reduction Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • lifted_coordinate Y e i) :
    reduce Y e ⟨Y.pd j x, partial_derivative_mem_lift j x.2⟩ = ∑ i, P.pd j (c i) • lifted_coordinate Y e i := by
  have h0 : x - ∑ i, c i • graded_generator_1 Y e i ∈ specialized_polynomial_system Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, lifted_coordinate]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (exists_geometric_bound_of_generators Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [reduction_lift, graded_generator_1] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (exists_geometric_bound_of_generators Y - e) = 0 := by simp [exists_geometric_bound_of_generators, Y.partial_y_eq_zero]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [partial_smul_basis] at hd
  have h1 : (⟨Y.pd j x, partial_derivative_mem_lift j x.2⟩ : exists_lift_of_reduction Y e) - ∑ i, P.pd j (c i) • graded_generator_1 Y e i =
      ⟨Y.pd j o, partial_derivative_mem_lift j o.2⟩ * (reduction_lift Y e - e) := by
    apply Subtype.ext
    simp [reduction_lift, graded_generator_1]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, partial_derivative_mem_lift j x.2⟩ : exists_lift_of_reduction Y e) -
      ∑ i, P.pd j (c i) • graded_generator_1 Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [lifted_coordinate] using h2

theorem derivative_matrix_eq_map_partial (e : ℕ) (j : 𝓑.sta_100 ⊕ ι) (f : exists_lift_of_reduction Y e) :
    reduction_matrix_representation Y e ⟨Y.pd j f, partial_derivative_mem_lift j f.2⟩ = (reduction_matrix_representation Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, multiplication_matrix_entry, multiplication_matrix_entry]
  set c := fun i => (adjoin_basis Y e).repr (reduce Y e (f * graded_generator_1 Y e b)) i with h_arg_12545
  have hc : reduce Y e (f * graded_generator_1 Y e b) = ∑ i, c i • lifted_coordinate Y e i := by
    conv_lhs => rw [← (adjoin_basis Y e).sum_repr (reduce Y e (f * graded_generator_1 Y e b))]
    simp [c, adjoin_basis_apply]
  have hd := partial_eq_sum_partial_coeff e j (f * graded_generator_1 Y e b) c hc
  have : (⟨Y.pd j ((f * graded_generator_1 Y e b : exists_lift_of_reduction Y e) : Y.E), partial_derivative_mem_lift j (f * graded_generator_1 Y e b).2⟩ :
      exists_lift_of_reduction Y e) = ⟨Y.pd j f, partial_derivative_mem_lift j f.2⟩ * graded_generator_1 Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, graded_generator_1, Y.partial_y_eq_zero, mul_comm])
  rw [this] at hd
  rw [hd, adjoin_basis_repr_sum]

theorem nat_cast_sub_parameter_ne_zero (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem reduction_eq_aeval_sub (p : 𝓑.sta_100 ⊕ ι) : Y.exists_bounded_homogeneous_reduction p = aeval (exists_geometric_bound_of_generators Y) (X - C (P.x p 𝓑.t)) := by
  simp [GermEmbedding.exists_bounded_homogeneous_reduction, exists_geometric_bound_of_generators]

theorem homogeneous_reduction_ne_zero (p : 𝓑.sta_100 ⊕ ι) : Y.exists_bounded_homogeneous_reduction p ≠ 0 := by
  intro h
  rw [reduction_eq_aeval_sub] at h
  have := integral_relation_of_relatively_closed Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (exists_geometric_bound_of_generators Y)), ite_mul, map_omega_zero] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem kernel_mul_eq_dual_sum (p : 𝓑.sta_100 ⊕ ι) :
    Y.exists_bounded_homogeneous_reduction p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [GermEmbedding.kernel, mul_div_cancel₀ _ (homogeneous_reduction_ne_zero p)]

theorem kernel_mem_reduction_lift (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) : Y.kernel p ∈ exists_lift_of_reduction Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using nat_cast_sub_parameter_ne_zero (P := P) e p, ?_⟩
  rw [← reduction_eq_aeval_sub, kernel_mul_eq_dual_sum]
  refine gen_100.pol_100 _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (exists_geometric_bound_of_generators Y)]
  exact (generating_point_of_basis l).generating_point_mul_aeval _

variable (Y) in
def lift_basis_coordinate (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) : exists_lift_of_reduction Y e := ⟨Y.kernel p, kernel_mem_reduction_lift e p⟩

theorem reduce_dual_generator_sum (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) : reduce Y e (lift_basis_coordinate Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • graded_generator_1 Y e l) := by
  have h : aeval (reduction_lift Y e) (X - C (P.x p 𝓑.t)) * lift_basis_coordinate Y e p = ∑ l, P.x p (𝓑.dual l) • graded_generator_1 Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, coe_aeval_intermediate_field, lift_basis_coordinate, graded_generator_1]
    rw [← reduction_eq_aeval_sub, kernel_mul_eq_dual_sum]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, adjoin_aeval_eq_eval, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (nat_cast_sub_parameter_ne_zero e p), one_smul]

theorem generator_matrix_entry (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    reduction_matrix_representation Y e (graded_generator_1 Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [multiplication_matrix_entry, reduce_eq_sum_eval_smul e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [graded_generator_1, map_omega_mul]), adjoin_basis_repr_sum,
    eval_map_algebraMap]

theorem matrix_expansion_dual (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) : reduction_matrix_representation Y e (lift_basis_coordinate Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • reduction_matrix_representation Y e (graded_generator_1 Y e l) := by
  have : reduction_matrix_representation Y e (lift_basis_coordinate Y e p) =
      reduction_matrix_representation Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • graded_generator_1 Y e l) := by
    simp only [reduction_matrix_representation, AlgHom.comp_apply, reduce_dual_generator_sum]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem aeval_nat_mem_generated_field (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.fg_adjoin_and_is_transcendence_basis {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem coordinate_mem_linear_filtration (p : 𝓑.sta_100 ⊕ ι) (f : K) : P.x p f ∈ P.fg_adjoin_and_is_transcendence_basis {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem matrix_entry_mem_adjoin (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    reduction_matrix_representation Y e (lift_basis_coordinate Y e p) a b ∈ P.fg_adjoin_and_is_transcendence_basis {p} := by
  rw [matrix_expansion_dual, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (coordinate_mem_linear_filtration p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, generator_matrix_entry]
  exact mul_mem (coordinate_mem_linear_filtration p _) (aeval_nat_mem_generated_field e p _)

theorem map_aeval_simple_generator (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_basis_eq_aeval_diagonal (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, map_aeval_simple_generator]
  rw [this, Basis.repr_sum_self]

theorem trace_omega_1 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.pow_zero_eq, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.trace_power_specialization l h

theorem sum_product_extension_formula (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply aeval_injective_of_transcendental_2 (𝓑 := 𝓑)
  rw [← trace_basis_eq_aeval_diagonal, trace_omega_1]
  split_ifs <;> simp

variable [CharZero k]

theorem dual_zero_mul_rank_eq_one : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.trace_dual_basis_mul, trace_omega_1]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem trace_matrix_eq_inv_sub (e : ℕ) (p : 𝓑.sta_100 ⊕ ι) :
    (reduction_matrix_representation Y e (lift_basis_coordinate Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (reduction_matrix_representation Y e (graded_generator_1 Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, generator_matrix_entry]
    rw [← map_sum, sum_product_extension_formula]
    split_ifs <;> simp
  rw [matrix_expansion_dual, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, dual_zero_mul_rank_eq_one, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end ideal_norm_condition_7

theorem ideal_norm_estimate : ideal_norm_condition_7 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := ideal_norm_condition_7.exists_lift_of_reduction Y e
    mat := ideal_norm_condition_7.reduction_matrix_representation Y e
    der_100 := fun j _ hf => ideal_norm_condition_7.partial_derivative_mem_lift j hf
    matrix_entry_eq := fun j f => ideal_norm_condition_7.derivative_matrix_eq_map_partial e j f
    adjoin_mem := fun p => ideal_norm_condition_7.kernel_mem_reduction_lift e p
    adjoin_matrix_mem := fun p a b => ideal_norm_condition_7.matrix_entry_mem_adjoin e p a b
    matrix_eq_1 := fun p => ideal_norm_condition_7.trace_matrix_eq_inv_sub e p }⟩

end Corollaries_1.Curves_1
