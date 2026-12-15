import P.IsAlgebraicOfEvalRoot_M48746

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem exists_generic_evaluation (measure_estimate_of_continuous_graph : root_relation_place_condition) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι] (e : Module.Basis ι ℂ A)
    (ψ : A) (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (x x' : A →ₐ[ℂ] ℂ) (m n δ : ℕ),
      Module.rank ℂ (A ⧸ RingHom.ker x ^ m * RingHom.ker x' ^ n) = (δ + 1 : ℕ) → ({x, x'} : Set _).ncard < δ →
      Subalgebra.toSubmodule (tensor_power_eval (RingHom.ker x ^ m * RingHom.ker x' ^ n)) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ RingHom.ker x ^ m * RingHom.ker x' ^ n := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := exists_countable_field_of_definition e ψ hψ
  obtain ⟨a, ha⟩ := exists_siegel_vector K₀ hK s
  refine ⟨a, fun x x' m n δ hr hδ hsup β hβ => ?_⟩
  obtain ⟨K₁, trace_bound_of_entry_bounds, hx⟩ := hS {x, x'} (toFinite _)
  have hle : ∀ y, EvenThetaFamily e K₀ y → EvenThetaFamily e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have hlo_136 := span_even_theta_family_eq (hle _ h₁) (kernel_power_product_condition (hle _ h₁) (fun i j => hle _ (hm i j))
    x x' (hx x (by simp)) (hx x' (by simp)) m n)
  refine measure_estimate_of_continuous_graph ι A e K₀ K₁ {w | w ∈ tensor_power_eval (RingHom.ker x ^ m * RingHom.ker x' ^ n) ∧ EvenThetaFamily e K₁.toSubfield w}
    s i₀ a δ ha (fun w hw => hw.2) (trace_bound_of_entry_bounds.trans_lt (by exact_mod_cast hδ))
    (by rw [hlo_136, rank_quotient_tensor_eval hr]) (by rw [hlo_136, hsup]) ?_
  rw [hlo_136]
  exact mem_tensor_power_eval_iff.2 ⟨β, hβ⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
