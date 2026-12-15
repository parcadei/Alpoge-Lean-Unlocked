import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.PrimrecPow_M77176

namespace int_106.IntegralExtension_3

open Height NumberField Polynomial Module IntermediateField Int_102

theorem cartier_operator_pow_sub_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := primrec_pow.to_comp.comp hf hg

theorem add_residue_representatives {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem coeff_mul_sub_extremes_mem {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end int_106.IntegralExtension_3
