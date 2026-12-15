import P.SumPullbackEqOfBilinearFormEq_M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def EvenThetaFamily (y : A) : Prop := ∀ i, e.repr y i ∈ K

def ideal_condition_1 (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ EvenThetaFamily e K w}

variable {e K}

namespace EvenThetaFamily

private theorem exists_bounded_local_ideal_expansion : EvenThetaFamily e K 0 := fun i => by simp

private theorem add {y z : A} (hy : EvenThetaFamily e K y) (hz : EvenThetaFamily e K z) : EvenThetaFamily e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem fg_adjoin_and_is_transcendence_basis {y z : A} (hy : EvenThetaFamily e K y) (hz : EvenThetaFamily e K z) : EvenThetaFamily e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : EvenThetaFamily e K y) : EvenThetaFamily e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem pol_100 {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, EvenThetaFamily e K (v j)) :
    EvenThetaFamily e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (EvenThetaFamily e K) (fun _ _ => add) exists_bounded_local_ideal_expansion h

private theorem exists_integer_basis_of_coeff_bound (j : ι) : EvenThetaFamily e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end EvenThetaFamily

private theorem basis_scalar_matrix_mul_coordinates (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem EvenThetaFamily.mul (hm : ∀ i j, EvenThetaFamily e K (e i * e j)) {y z : A} (hy : EvenThetaFamily e K y)
    (hz : EvenThetaFamily e K z) : EvenThetaFamily e K (y * z) := by
  rw [← basis_scalar_matrix_mul_coordinates e y, ← basis_scalar_matrix_mul_coordinates e z, Finset.sum_mul_sum]
  refine EvenThetaFamily.pol_100 fun i _ => EvenThetaFamily.pol_100 fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact EvenThetaFamily.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem ideal_submodule_top : ideal_condition_1 e K ⊤ := fun y _ => by
  rw [← basis_scalar_matrix_mul_coordinates e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, EvenThetaFamily.exists_integer_basis_of_coeff_bound i⟩)

private theorem kernel_condition_of_eval_mem (h₁ : EvenThetaFamily e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    ideal_condition_1 e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← basis_scalar_matrix_mul_coordinates e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, basis_scalar_matrix_mul_coordinates]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (EvenThetaFamily.exists_integer_basis_of_coeff_bound i).fg_adjoin_and_is_transcendence_basis (EvenThetaFamily.smul (hx i) h₁)

private theorem ideal_condition_1.mul (hm : ∀ i j, EvenThetaFamily e K (e i * e j)) {I J : Ideal A}
    (hI : ideal_condition_1 e K I) (blo_104 : ideal_condition_1 e K J) : ideal_condition_1 e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (blo_104 b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, wed_100, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 wed_100.1, hu.2.mul hm wed_100.2⟩

private theorem ideal_condition_1.pow (hm : ∀ i j, EvenThetaFamily e K (e i * e j)) {I : Ideal A}
    (hI : ideal_condition_1 e K I) (n : ℕ) : ideal_condition_1 e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact ideal_submodule_top
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem kernel_power_product_condition (h₁ : EvenThetaFamily e K 1) (hm : ∀ i j, EvenThetaFamily e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    ideal_condition_1 e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((kernel_condition_of_eval_mem h₁ x hx).pow hm m).mul hm ((kernel_condition_of_eval_mem h₁ x' hx').pow hm n)

def tensor_power_eval (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem mem_tensor_power_eval_iff {I : Ideal A} {y : A} : y ∈ tensor_power_eval I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [tensor_power_eval, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem span_even_theta_family_eq (h₁ : EvenThetaFamily e K 1) {I : Ideal A} (hI : ideal_condition_1 e K I) :
    Submodule.span ℂ {w | w ∈ tensor_power_eval I ∧ EvenThetaFamily e K w} = Subalgebra.toSubmodule (tensor_power_eval I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := mem_tensor_power_eval_iff.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨mem_tensor_power_eval_iff.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(tensor_power_eval I).one_mem, h₁⟩)

theorem rank_quotient_tensor_eval {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (tensor_power_eval I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have exists_det_difference_representation : Subalgebra.toSubmodule (tensor_power_eval I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [exists_det_difference_representation, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
