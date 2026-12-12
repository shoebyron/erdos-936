module

import Erdos936.Main
import Erdos936.StatementCheck
import OAI.NumberTheory.ABC.Effective.Main

-- Explicit type and axiom checks for upstream dependency and all four target theorems
#check @OAI.NumberTheory.ABC.Effective.log_radical_bound
#print axioms OAI.NumberTheory.ABC.Effective.log_radical_bound

#check @Erdos936.erdos_936.variants.two_pow_add_one
#print axioms Erdos936.erdos_936.variants.two_pow_add_one

#check @Erdos936.erdos_936.variants.two_pow_sub_one
#print axioms Erdos936.erdos_936.variants.two_pow_sub_one

#check @Erdos936.erdos_936.variants.factorial_add_one
#print axioms Erdos936.erdos_936.variants.factorial_add_one

#check @Erdos936.erdos_936.variants.factorial_sub_one
#print axioms Erdos936.erdos_936.variants.factorial_sub_one
