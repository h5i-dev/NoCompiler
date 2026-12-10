import Person.ConvBodyMeets
open NoCompiler NoCompiler.Typed Person.ConvBodyMeets
set_option maxRecDepth 200000
open Export.conv_body_rq_typed
theorem ckRq : fn__ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii.check Person.ConvFinal.cRcF = true := by native_decide
theorem ckPd : fn_nc_pair_dot.check Person.ConvFinal.cRcF = true := by native_decide
theorem ckBody : fn_nc_conv_body.check Person.ConvFinal.cRcF = true := by native_decide
