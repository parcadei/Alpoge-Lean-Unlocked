import P.ResidueMatrixCondition_M90018
import P.SumAbsLogFinitePlacesLe_M87450

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.FiniteMatrixFamily_1
open Matrix
open SiegelGeometry (power_series_order_ideal)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem sum_100 {I : Type} [Fintype I] {f : I → Matrix α (power_series_order_ideal h) ℚ} {S : Matrix (power_series_order_ideal g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem polynomial_expression_bound_map_of_monomials {W : SiegelGeometry.WittCoordinateLift h} (s : W ∈ SiegelGeometry.exi_130 h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (power_series_order_ideal h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : power_series_order_ideal h → ℚ,
      (P *ᵥ fun i => ((local_parameter ℚ f *ᵥ x) i : ℂ)) = N *ᵥ SiegelGeometry.derivation_to_triples W *ᵥ fun i => ((D • x) i : ℂ)) :
    local_parameter ℝ f * -SiegelGeometry.complex_of_rooted_direction_system W = j * local_parameter ℝ f := by
  have a : P * local_parameter ℂ f = (D : ℂ) • (N * SiegelGeometry.derivation_to_triples W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : power_series_order_ideal h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (local_parameter ℝ f).map Complex.ofReal = local_parameter ℂ f := by ext; simp
  have b : P * (local_parameter ℝ f * -SiegelGeometry.complex_of_rooted_direction_system W).map Complex.ofReal = P * (j * local_parameter ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      complexify_eq_imaginary_smul s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (local_parameter ℝ f * -SiegelGeometry.complex_of_rooted_direction_system W) p q) (a₂ := fun p => (j * local_parameter ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem matrix_relation_of_modular_compatibility {f : Matrix α (power_series_order_ideal h) ℤ} {ρ : Matrix α α compatible_residues} {U : SiegelGeometry.upper_half_plane_relation h compatible_residues} {u : ℕ → SiegelGeometry.upper_half_plane_relation h ℤ}
    (e : ∀ N : ℕ+, pow_100 N U = local_parameter (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : power_series_order_ideal h → ℤ),
      pow_100 N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    local_parameter compatible_residues f * U = ρ * local_parameter compatible_residues f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [pow_100, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (int_matrix_to_rat : multivariate_polynomial_condition_3) {σ} {W : SiegelGeometry.WittCoordinateLift h} {u} (mk : SiegelGeometry.GaloisLevelCompatibility σ W W u) :
    ∃ U : SiegelGeometry.upper_half_plane_relation h compatible_residues, ∀ N : ℕ+, pow_100 N U = local_parameter (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (int_matrix_to_rat.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.cyclotomic_exponents_compatible N N' N'.2 d a b)

end TorsionPoints_1.P.FiniteMatrixFamily_1
