float p002_truncate_number(float number)
/*@ With (k : Z)
    Require emp &&
            0 <= k &&
            k <= 2147483647 &&
            fp32_isFinite(number) &&
            fp32_ge(number, Z_to_fp32(k)) &&
            fp32_lt(number, Z_to_fp32(k + 1)) &&
            fp32_isFinite(fp32_sub(number, Z_to_fp32(k)))
    Ensure __return == fp32_sub(number, Z_to_fp32(k)) &&
           fp32_ge(__return, fp32(0.0)) &&
           fp32_lt(__return, fp32(1.0)) &&
           emp
*/
{
    int integer_part = (int)number;
    return number - (float)integer_part;
}
